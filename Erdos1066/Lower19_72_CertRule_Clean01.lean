module

public import Erdos1066.Lower19_72_CertRule_Clean01_Chk0
public import Erdos1066.Lower19_72_CertRule_Clean01_Chk1
public import Erdos1066.Lower19_72_CertRule_Clean01_Chk2
public import Erdos1066.Lower19_72_CertRule_Clean01_Chk3

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleClean01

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

private theorem clean01_outPool_all : ∀ i < 2551, (clean01_checkOutPoolOne) i = true := fun i hi =>
  if h : i < 1160 then
    if h : i < 464 then
      if h : i < 232 then
        checkRangeFast_sound clean01_outPool_chk_0 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_outPool_chk_1 (by omega) (by omega)
    else
      if h : i < 696 then
        checkRangeFast_sound clean01_outPool_chk_2 (by omega) (by omega)
      else
        if h : i < 928 then
          checkRangeFast_sound clean01_outPool_chk_3 (by omega) (by omega)
        else
          checkRangeFast_sound clean01_outPool_chk_4 (by omega) (by omega)
  else
    if h : i < 1856 then
      if h : i < 1392 then
        checkRangeFast_sound clean01_outPool_chk_5 (by omega) (by omega)
      else
        if h : i < 1624 then
          checkRangeFast_sound clean01_outPool_chk_6 (by omega) (by omega)
        else
          checkRangeFast_sound clean01_outPool_chk_7 (by omega) (by omega)
    else
      if h : i < 2088 then
        checkRangeFast_sound clean01_outPool_chk_8 (by omega) (by omega)
      else
        if h : i < 2320 then
          checkRangeFast_sound clean01_outPool_chk_9 (by omega) (by omega)
        else
          checkRangeFast_sound clean01_outPool_chk_10 (by omega) (by omega)

private theorem clean01_exttbl_all : ∀ i < 80, (clean01_checkExtTblRow) i = true := fun i hi =>
  if h : i < 32 then
    if h : i < 16 then
      checkRangeFast_sound clean01_exttbl_chk_0 (by omega) (by omega)
    else
      checkRangeFast_sound clean01_exttbl_chk_1 (by omega) (by omega)
  else
    if h : i < 48 then
      checkRangeFast_sound clean01_exttbl_chk_2 (by omega) (by omega)
    else
      if h : i < 64 then
        checkRangeFast_sound clean01_exttbl_chk_3 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_exttbl_chk_4 (by omega) (by omega)

private theorem clean01_gMeta_all : ∀ i < 4282, (clean01_checkGMetaOne) i = true := fun i hi =>
  if h : i < 2142 then
    if h : i < 1072 then
      if h : i < 536 then
        checkRangeFast_sound clean01_gMeta_chk_0 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_gMeta_chk_1 (by omega) (by omega)
    else
      if h : i < 1607 then
        checkRangeFast_sound clean01_gMeta_chk_2 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_gMeta_chk_3 (by omega) (by omega)
  else
    if h : i < 3212 then
      if h : i < 2677 then
        checkRangeFast_sound clean01_gMeta_chk_4 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_gMeta_chk_5 (by omega) (by omega)
    else
      if h : i < 3747 then
        checkRangeFast_sound clean01_gMeta_chk_6 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_gMeta_chk_7 (by omega) (by omega)

private theorem clean01_gTrans_all : ∀ i < 4282, (clean01_checkGTransOne) i = true := fun i hi =>
  if h : i < 1948 then
    if h : i < 780 then
      if h : i < 390 then
        checkRangeFast_sound clean01_gTrans_chk_0 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_gTrans_chk_1 (by omega) (by omega)
    else
      if h : i < 1170 then
        checkRangeFast_sound clean01_gTrans_chk_2 (by omega) (by omega)
      else
        if h : i < 1559 then
          checkRangeFast_sound clean01_gTrans_chk_3 (by omega) (by omega)
        else
          checkRangeFast_sound clean01_gTrans_chk_4 (by omega) (by omega)
  else
    if h : i < 3115 then
      if h : i < 2337 then
        checkRangeFast_sound clean01_gTrans_chk_5 (by omega) (by omega)
      else
        if h : i < 2726 then
          checkRangeFast_sound clean01_gTrans_chk_6 (by omega) (by omega)
        else
          checkRangeFast_sound clean01_gTrans_chk_7 (by omega) (by omega)
    else
      if h : i < 3504 then
        checkRangeFast_sound clean01_gTrans_chk_8 (by omega) (by omega)
      else
        if h : i < 3893 then
          checkRangeFast_sound clean01_gTrans_chk_9 (by omega) (by omega)
        else
          checkRangeFast_sound clean01_gTrans_chk_10 (by omega) (by omega)

private theorem clean01_tgt_all : ∀ i < 4282, (clean01_checkTgtOne) i = true := fun i hi =>
  if h : i < 2142 then
    if h : i < 1072 then
      if h : i < 536 then
        checkRangeFast_sound clean01_tgt_chk_0 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_tgt_chk_1 (by omega) (by omega)
    else
      if h : i < 1607 then
        checkRangeFast_sound clean01_tgt_chk_2 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_tgt_chk_3 (by omega) (by omega)
  else
    if h : i < 3212 then
      if h : i < 2677 then
        checkRangeFast_sound clean01_tgt_chk_4 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_tgt_chk_5 (by omega) (by omega)
    else
      if h : i < 3747 then
        checkRangeFast_sound clean01_tgt_chk_6 (by omega) (by omega)
      else
        checkRangeFast_sound clean01_tgt_chk_7 (by omega) (by omega)

private theorem clean01_stbl_all : ∀ i < 29, (checkStepTblRow clean01_stMap clean01_rcps clean01_stepTbl clean01_Ns) i = true := fun i hi =>
  if h : i < 15 then
    if h : i < 8 then
      checkRangeFast_sound clean01_stbl_chk_0 (by omega) (by omega)
    else
      checkRangeFast_sound clean01_stbl_chk_1 (by omega) (by omega)
  else
    if h : i < 22 then
      checkRangeFast_sound clean01_stbl_chk_2 (by omega) (by omega)
    else
      checkRangeFast_sound clean01_stbl_chk_3 (by omega) (by omega)

private theorem clean01_vst_all : ∀ i < 122696, (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) i = true := fun i hi =>
  if h : i < 51868 then
    if h : i < 23442 then
      if h : i < 11567 then
        if h : i < 4184 then
          if h : i < 1883 then
            if h : i < 878 then
              if h : i < 445 then
                if h : i < 177 then
                  if h : i < 74 then
                    checkRangeFast_sound clean01_vst_chk_0 (by omega) (by omega)
                  else
                    if h : i < 134 then
                      checkRangeFast_sound clean01_vst_chk_1 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_2 (by omega) (by omega)
                else
                  if h : i < 308 then
                    if h : i < 253 then
                      checkRangeFast_sound clean01_vst_chk_3 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_4 (by omega) (by omega)
                  else
                    if h : i < 360 then
                      checkRangeFast_sound clean01_vst_chk_5 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_6 (by omega) (by omega)
              else
                if h : i < 657 then
                  if h : i < 560 then
                    if h : i < 499 then
                      checkRangeFast_sound clean01_vst_chk_7 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_8 (by omega) (by omega)
                  else
                    if h : i < 585 then
                      checkRangeFast_sound clean01_vst_chk_9 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_10 (by omega) (by omega)
                else
                  if h : i < 779 then
                    if h : i < 715 then
                      checkRangeFast_sound clean01_vst_chk_11 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_12 (by omega) (by omega)
                  else
                    if h : i < 829 then
                      checkRangeFast_sound clean01_vst_chk_13 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_14 (by omega) (by omega)
            else
              if h : i < 1374 then
                if h : i < 1134 then
                  if h : i < 1008 then
                    if h : i < 955 then
                      checkRangeFast_sound clean01_vst_chk_15 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_16 (by omega) (by omega)
                  else
                    if h : i < 1068 then
                      checkRangeFast_sound clean01_vst_chk_17 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_18 (by omega) (by omega)
                else
                  if h : i < 1218 then
                    if h : i < 1169 then
                      checkRangeFast_sound clean01_vst_chk_19 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_20 (by omega) (by omega)
                  else
                    if h : i < 1287 then
                      checkRangeFast_sound clean01_vst_chk_21 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_22 (by omega) (by omega)
              else
                if h : i < 1624 then
                  if h : i < 1521 then
                    if h : i < 1437 then
                      checkRangeFast_sound clean01_vst_chk_23 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_24 (by omega) (by omega)
                  else
                    if h : i < 1592 then
                      checkRangeFast_sound clean01_vst_chk_25 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_26 (by omega) (by omega)
                else
                  if h : i < 1730 then
                    if h : i < 1673 then
                      checkRangeFast_sound clean01_vst_chk_27 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_28 (by omega) (by omega)
                  else
                    if h : i < 1825 then
                      checkRangeFast_sound clean01_vst_chk_29 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_30 (by omega) (by omega)
          else
            if h : i < 2798 then
              if h : i < 2273 then
                if h : i < 2046 then
                  if h : i < 1932 then
                    checkRangeFast_sound clean01_vst_chk_31 (by omega) (by omega)
                  else
                    if h : i < 1992 then
                      checkRangeFast_sound clean01_vst_chk_32 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_33 (by omega) (by omega)
                else
                  if h : i < 2132 then
                    if h : i < 2087 then
                      checkRangeFast_sound clean01_vst_chk_34 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_35 (by omega) (by omega)
                  else
                    if h : i < 2184 then
                      checkRangeFast_sound clean01_vst_chk_36 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_37 (by omega) (by omega)
              else
                if h : i < 2559 then
                  if h : i < 2422 then
                    if h : i < 2354 then
                      checkRangeFast_sound clean01_vst_chk_38 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_39 (by omega) (by omega)
                  else
                    if h : i < 2474 then
                      checkRangeFast_sound clean01_vst_chk_40 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_41 (by omega) (by omega)
                else
                  if h : i < 2671 then
                    if h : i < 2616 then
                      checkRangeFast_sound clean01_vst_chk_42 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_43 (by omega) (by omega)
                  else
                    if h : i < 2731 then
                      checkRangeFast_sound clean01_vst_chk_44 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_45 (by omega) (by omega)
            else
              if h : i < 3460 then
                if h : i < 3175 then
                  if h : i < 3018 then
                    if h : i < 2936 then
                      checkRangeFast_sound clean01_vst_chk_46 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_47 (by omega) (by omega)
                  else
                    if h : i < 3087 then
                      checkRangeFast_sound clean01_vst_chk_48 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_49 (by omega) (by omega)
                else
                  if h : i < 3334 then
                    if h : i < 3250 then
                      checkRangeFast_sound clean01_vst_chk_50 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_51 (by omega) (by omega)
                  else
                    if h : i < 3396 then
                      checkRangeFast_sound clean01_vst_chk_52 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_53 (by omega) (by omega)
              else
                if h : i < 3882 then
                  if h : i < 3690 then
                    if h : i < 3564 then
                      checkRangeFast_sound clean01_vst_chk_54 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_55 (by omega) (by omega)
                  else
                    if h : i < 3767 then
                      checkRangeFast_sound clean01_vst_chk_56 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_57 (by omega) (by omega)
                else
                  if h : i < 4066 then
                    if h : i < 3951 then
                      checkRangeFast_sound clean01_vst_chk_58 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_59 (by omega) (by omega)
                  else
                    if h : i < 4117 then
                      checkRangeFast_sound clean01_vst_chk_60 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_61 (by omega) (by omega)
        else
          if h : i < 7787 then
            if h : i < 5704 then
              if h : i < 4841 then
                if h : i < 4503 then
                  if h : i < 4300 then
                    checkRangeFast_sound clean01_vst_chk_62 (by omega) (by omega)
                  else
                    if h : i < 4423 then
                      checkRangeFast_sound clean01_vst_chk_63 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_64 (by omega) (by omega)
                else
                  if h : i < 4704 then
                    if h : i < 4608 then
                      checkRangeFast_sound clean01_vst_chk_65 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_66 (by omega) (by omega)
                  else
                    if h : i < 4809 then
                      checkRangeFast_sound clean01_vst_chk_67 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_68 (by omega) (by omega)
              else
                if h : i < 5281 then
                  if h : i < 4995 then
                    if h : i < 4912 then
                      checkRangeFast_sound clean01_vst_chk_69 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_70 (by omega) (by omega)
                  else
                    if h : i < 5149 then
                      checkRangeFast_sound clean01_vst_chk_71 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_72 (by omega) (by omega)
                else
                  if h : i < 5500 then
                    if h : i < 5407 then
                      checkRangeFast_sound clean01_vst_chk_73 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_74 (by omega) (by omega)
                  else
                    if h : i < 5614 then
                      checkRangeFast_sound clean01_vst_chk_75 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_76 (by omega) (by omega)
            else
              if h : i < 6675 then
                if h : i < 6246 then
                  if h : i < 5980 then
                    if h : i < 5799 then
                      checkRangeFast_sound clean01_vst_chk_77 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_78 (by omega) (by omega)
                  else
                    if h : i < 6107 then
                      checkRangeFast_sound clean01_vst_chk_79 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_80 (by omega) (by omega)
                else
                  if h : i < 6482 then
                    if h : i < 6340 then
                      checkRangeFast_sound clean01_vst_chk_81 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_82 (by omega) (by omega)
                  else
                    if h : i < 6561 then
                      checkRangeFast_sound clean01_vst_chk_83 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_84 (by omega) (by omega)
              else
                if h : i < 7272 then
                  if h : i < 6988 then
                    if h : i < 6866 then
                      checkRangeFast_sound clean01_vst_chk_85 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_86 (by omega) (by omega)
                  else
                    if h : i < 7137 then
                      checkRangeFast_sound clean01_vst_chk_87 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_88 (by omega) (by omega)
                else
                  if h : i < 7460 then
                    if h : i < 7363 then
                      checkRangeFast_sound clean01_vst_chk_89 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_90 (by omega) (by omega)
                  else
                    if h : i < 7648 then
                      checkRangeFast_sound clean01_vst_chk_91 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_92 (by omega) (by omega)
          else
            if h : i < 9710 then
              if h : i < 8693 then
                if h : i < 8153 then
                  if h : i < 7927 then
                    checkRangeFast_sound clean01_vst_chk_93 (by omega) (by omega)
                  else
                    if h : i < 8035 then
                      checkRangeFast_sound clean01_vst_chk_94 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_95 (by omega) (by omega)
                else
                  if h : i < 8421 then
                    if h : i < 8244 then
                      checkRangeFast_sound clean01_vst_chk_96 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_97 (by omega) (by omega)
                  else
                    if h : i < 8555 then
                      checkRangeFast_sound clean01_vst_chk_98 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_99 (by omega) (by omega)
              else
                if h : i < 9200 then
                  if h : i < 8905 then
                    if h : i < 8823 then
                      checkRangeFast_sound clean01_vst_chk_100 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_101 (by omega) (by omega)
                  else
                    if h : i < 9073 then
                      checkRangeFast_sound clean01_vst_chk_102 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_103 (by omega) (by omega)
                else
                  if h : i < 9443 then
                    if h : i < 9333 then
                      checkRangeFast_sound clean01_vst_chk_104 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_105 (by omega) (by omega)
                  else
                    if h : i < 9581 then
                      checkRangeFast_sound clean01_vst_chk_106 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_107 (by omega) (by omega)
            else
              if h : i < 10592 then
                if h : i < 10223 then
                  if h : i < 9958 then
                    if h : i < 9825 then
                      checkRangeFast_sound clean01_vst_chk_108 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_109 (by omega) (by omega)
                  else
                    if h : i < 10108 then
                      checkRangeFast_sound clean01_vst_chk_110 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_111 (by omega) (by omega)
                else
                  if h : i < 10413 then
                    if h : i < 10306 then
                      checkRangeFast_sound clean01_vst_chk_112 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_113 (by omega) (by omega)
                  else
                    if h : i < 10476 then
                      checkRangeFast_sound clean01_vst_chk_114 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_115 (by omega) (by omega)
              else
                if h : i < 11012 then
                  if h : i < 10821 then
                    if h : i < 10685 then
                      checkRangeFast_sound clean01_vst_chk_116 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_117 (by omega) (by omega)
                  else
                    if h : i < 10920 then
                      checkRangeFast_sound clean01_vst_chk_118 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_119 (by omega) (by omega)
                else
                  if h : i < 11292 then
                    if h : i < 11184 then
                      checkRangeFast_sound clean01_vst_chk_120 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_121 (by omega) (by omega)
                  else
                    if h : i < 11405 then
                      checkRangeFast_sound clean01_vst_chk_122 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_123 (by omega) (by omega)
      else
        if h : i < 17123 then
          if h : i < 14582 then
            if h : i < 13646 then
              if h : i < 12508 then
                if h : i < 11969 then
                  if h : i < 11690 then
                    checkRangeFast_sound clean01_vst_chk_124 (by omega) (by omega)
                  else
                    if h : i < 11845 then
                      checkRangeFast_sound clean01_vst_chk_125 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_126 (by omega) (by omega)
                else
                  if h : i < 12239 then
                    if h : i < 12074 then
                      checkRangeFast_sound clean01_vst_chk_127 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_128 (by omega) (by omega)
                  else
                    if h : i < 12369 then
                      checkRangeFast_sound clean01_vst_chk_129 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_130 (by omega) (by omega)
              else
                if h : i < 13019 then
                  if h : i < 12753 then
                    if h : i < 12641 then
                      checkRangeFast_sound clean01_vst_chk_131 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_132 (by omega) (by omega)
                  else
                    if h : i < 12900 then
                      checkRangeFast_sound clean01_vst_chk_133 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_134 (by omega) (by omega)
                else
                  if h : i < 13334 then
                    if h : i < 13185 then
                      checkRangeFast_sound clean01_vst_chk_135 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_136 (by omega) (by omega)
                  else
                    if h : i < 13554 then
                      checkRangeFast_sound clean01_vst_chk_137 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_138 (by omega) (by omega)
            else
              if h : i < 14023 then
                if h : i < 13831 then
                  if h : i < 13733 then
                    if h : i < 13690 then
                      checkRangeFast_sound clean01_vst_chk_139 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_140 (by omega) (by omega)
                  else
                    if h : i < 13788 then
                      checkRangeFast_sound clean01_vst_chk_141 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_142 (by omega) (by omega)
                else
                  if h : i < 13924 then
                    if h : i < 13858 then
                      checkRangeFast_sound clean01_vst_chk_143 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_144 (by omega) (by omega)
                  else
                    if h : i < 13977 then
                      checkRangeFast_sound clean01_vst_chk_145 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_146 (by omega) (by omega)
              else
                if h : i < 14287 then
                  if h : i < 14167 then
                    if h : i < 14102 then
                      checkRangeFast_sound clean01_vst_chk_147 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_148 (by omega) (by omega)
                  else
                    if h : i < 14207 then
                      checkRangeFast_sound clean01_vst_chk_149 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_150 (by omega) (by omega)
                else
                  if h : i < 14431 then
                    if h : i < 14348 then
                      checkRangeFast_sound clean01_vst_chk_151 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_152 (by omega) (by omega)
                  else
                    if h : i < 14476 then
                      checkRangeFast_sound clean01_vst_chk_153 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_154 (by omega) (by omega)
          else
            if h : i < 15814 then
              if h : i < 15110 then
                if h : i < 14804 then
                  if h : i < 14648 then
                    checkRangeFast_sound clean01_vst_chk_155 (by omega) (by omega)
                  else
                    if h : i < 14731 then
                      checkRangeFast_sound clean01_vst_chk_156 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_157 (by omega) (by omega)
                else
                  if h : i < 14959 then
                    if h : i < 14853 then
                      checkRangeFast_sound clean01_vst_chk_158 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_159 (by omega) (by omega)
                  else
                    if h : i < 15032 then
                      checkRangeFast_sound clean01_vst_chk_160 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_161 (by omega) (by omega)
              else
                if h : i < 15450 then
                  if h : i < 15247 then
                    if h : i < 15171 then
                      checkRangeFast_sound clean01_vst_chk_162 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_163 (by omega) (by omega)
                  else
                    if h : i < 15370 then
                      checkRangeFast_sound clean01_vst_chk_164 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_165 (by omega) (by omega)
                else
                  if h : i < 15610 then
                    if h : i < 15547 then
                      checkRangeFast_sound clean01_vst_chk_166 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_167 (by omega) (by omega)
                  else
                    if h : i < 15711 then
                      checkRangeFast_sound clean01_vst_chk_168 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_169 (by omega) (by omega)
            else
              if h : i < 16574 then
                if h : i < 16262 then
                  if h : i < 16012 then
                    if h : i < 15917 then
                      checkRangeFast_sound clean01_vst_chk_170 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_171 (by omega) (by omega)
                  else
                    if h : i < 16156 then
                      checkRangeFast_sound clean01_vst_chk_172 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_173 (by omega) (by omega)
                else
                  if h : i < 16443 then
                    if h : i < 16391 then
                      checkRangeFast_sound clean01_vst_chk_174 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_175 (by omega) (by omega)
                  else
                    if h : i < 16506 then
                      checkRangeFast_sound clean01_vst_chk_176 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_177 (by omega) (by omega)
              else
                if h : i < 16833 then
                  if h : i < 16693 then
                    if h : i < 16627 then
                      checkRangeFast_sound clean01_vst_chk_178 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_179 (by omega) (by omega)
                  else
                    if h : i < 16773 then
                      checkRangeFast_sound clean01_vst_chk_180 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_181 (by omega) (by omega)
                else
                  if h : i < 16998 then
                    if h : i < 16926 then
                      checkRangeFast_sound clean01_vst_chk_182 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_183 (by omega) (by omega)
                  else
                    if h : i < 17056 then
                      checkRangeFast_sound clean01_vst_chk_184 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_185 (by omega) (by omega)
        else
          if h : i < 20089 then
            if h : i < 18611 then
              if h : i < 17778 then
                if h : i < 17423 then
                  if h : i < 17247 then
                    checkRangeFast_sound clean01_vst_chk_186 (by omega) (by omega)
                  else
                    if h : i < 17343 then
                      checkRangeFast_sound clean01_vst_chk_187 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_188 (by omega) (by omega)
                else
                  if h : i < 17612 then
                    if h : i < 17490 then
                      checkRangeFast_sound clean01_vst_chk_189 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_190 (by omega) (by omega)
                  else
                    if h : i < 17692 then
                      checkRangeFast_sound clean01_vst_chk_191 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_192 (by omega) (by omega)
              else
                if h : i < 18182 then
                  if h : i < 17957 then
                    if h : i < 17848 then
                      checkRangeFast_sound clean01_vst_chk_193 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_194 (by omega) (by omega)
                  else
                    if h : i < 18080 then
                      checkRangeFast_sound clean01_vst_chk_195 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_196 (by omega) (by omega)
                else
                  if h : i < 18376 then
                    if h : i < 18275 then
                      checkRangeFast_sound clean01_vst_chk_197 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_198 (by omega) (by omega)
                  else
                    if h : i < 18511 then
                      checkRangeFast_sound clean01_vst_chk_199 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_200 (by omega) (by omega)
            else
              if h : i < 19437 then
                if h : i < 19075 then
                  if h : i < 18827 then
                    if h : i < 18699 then
                      checkRangeFast_sound clean01_vst_chk_201 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_202 (by omega) (by omega)
                  else
                    if h : i < 18926 then
                      checkRangeFast_sound clean01_vst_chk_203 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_204 (by omega) (by omega)
                else
                  if h : i < 19237 then
                    if h : i < 19135 then
                      checkRangeFast_sound clean01_vst_chk_205 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_206 (by omega) (by omega)
                  else
                    if h : i < 19329 then
                      checkRangeFast_sound clean01_vst_chk_207 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_208 (by omega) (by omega)
              else
                if h : i < 19735 then
                  if h : i < 19602 then
                    if h : i < 19512 then
                      checkRangeFast_sound clean01_vst_chk_209 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_210 (by omega) (by omega)
                  else
                    if h : i < 19673 then
                      checkRangeFast_sound clean01_vst_chk_211 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_212 (by omega) (by omega)
                else
                  if h : i < 19913 then
                    if h : i < 19832 then
                      checkRangeFast_sound clean01_vst_chk_213 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_214 (by omega) (by omega)
                  else
                    if h : i < 19996 then
                      checkRangeFast_sound clean01_vst_chk_215 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_216 (by omega) (by omega)
          else
            if h : i < 21552 then
              if h : i < 20768 then
                if h : i < 20340 then
                  if h : i < 20173 then
                    checkRangeFast_sound clean01_vst_chk_217 (by omega) (by omega)
                  else
                    if h : i < 20265 then
                      checkRangeFast_sound clean01_vst_chk_218 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_219 (by omega) (by omega)
                else
                  if h : i < 20574 then
                    if h : i < 20467 then
                      checkRangeFast_sound clean01_vst_chk_220 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_221 (by omega) (by omega)
                  else
                    if h : i < 20664 then
                      checkRangeFast_sound clean01_vst_chk_222 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_223 (by omega) (by omega)
              else
                if h : i < 21141 then
                  if h : i < 20939 then
                    if h : i < 20841 then
                      checkRangeFast_sound clean01_vst_chk_224 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_225 (by omega) (by omega)
                  else
                    if h : i < 21033 then
                      checkRangeFast_sound clean01_vst_chk_226 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_227 (by omega) (by omega)
                else
                  if h : i < 21348 then
                    if h : i < 21255 then
                      checkRangeFast_sound clean01_vst_chk_228 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_229 (by omega) (by omega)
                  else
                    if h : i < 21454 then
                      checkRangeFast_sound clean01_vst_chk_230 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_231 (by omega) (by omega)
            else
              if h : i < 22444 then
                if h : i < 21949 then
                  if h : i < 21764 then
                    if h : i < 21662 then
                      checkRangeFast_sound clean01_vst_chk_232 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_233 (by omega) (by omega)
                  else
                    if h : i < 21857 then
                      checkRangeFast_sound clean01_vst_chk_234 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_235 (by omega) (by omega)
                else
                  if h : i < 22175 then
                    if h : i < 22082 then
                      checkRangeFast_sound clean01_vst_chk_236 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_237 (by omega) (by omega)
                  else
                    if h : i < 22318 then
                      checkRangeFast_sound clean01_vst_chk_238 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_239 (by omega) (by omega)
              else
                if h : i < 22917 then
                  if h : i < 22706 then
                    if h : i < 22578 then
                      checkRangeFast_sound clean01_vst_chk_240 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_241 (by omega) (by omega)
                  else
                    if h : i < 22823 then
                      checkRangeFast_sound clean01_vst_chk_242 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_243 (by omega) (by omega)
                else
                  if h : i < 23210 then
                    if h : i < 23051 then
                      checkRangeFast_sound clean01_vst_chk_244 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_245 (by omega) (by omega)
                  else
                    if h : i < 23322 then
                      checkRangeFast_sound clean01_vst_chk_246 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_247 (by omega) (by omega)
    else
      if h : i < 37469 then
        if h : i < 30617 then
          if h : i < 27043 then
            if h : i < 25302 then
              if h : i < 24325 then
                if h : i < 23822 then
                  if h : i < 23531 then
                    checkRangeFast_sound clean01_vst_chk_248 (by omega) (by omega)
                  else
                    if h : i < 23703 then
                      checkRangeFast_sound clean01_vst_chk_249 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_250 (by omega) (by omega)
                else
                  if h : i < 24044 then
                    if h : i < 23937 then
                      checkRangeFast_sound clean01_vst_chk_251 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_252 (by omega) (by omega)
                  else
                    if h : i < 24188 then
                      checkRangeFast_sound clean01_vst_chk_253 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_254 (by omega) (by omega)
              else
                if h : i < 24826 then
                  if h : i < 24560 then
                    if h : i < 24451 then
                      checkRangeFast_sound clean01_vst_chk_255 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_256 (by omega) (by omega)
                  else
                    if h : i < 24697 then
                      checkRangeFast_sound clean01_vst_chk_257 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_258 (by omega) (by omega)
                else
                  if h : i < 25056 then
                    if h : i < 24958 then
                      checkRangeFast_sound clean01_vst_chk_259 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_260 (by omega) (by omega)
                  else
                    if h : i < 25199 then
                      checkRangeFast_sound clean01_vst_chk_261 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_262 (by omega) (by omega)
            else
              if h : i < 26272 then
                if h : i < 25799 then
                  if h : i < 25532 then
                    if h : i < 25395 then
                      checkRangeFast_sound clean01_vst_chk_263 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_264 (by omega) (by omega)
                  else
                    if h : i < 25650 then
                      checkRangeFast_sound clean01_vst_chk_265 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_266 (by omega) (by omega)
                else
                  if h : i < 26098 then
                    if h : i < 25956 then
                      checkRangeFast_sound clean01_vst_chk_267 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_268 (by omega) (by omega)
                  else
                    if h : i < 26173 then
                      checkRangeFast_sound clean01_vst_chk_269 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_270 (by omega) (by omega)
              else
                if h : i < 26656 then
                  if h : i < 26448 then
                    if h : i < 26354 then
                      checkRangeFast_sound clean01_vst_chk_271 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_272 (by omega) (by omega)
                  else
                    if h : i < 26535 then
                      checkRangeFast_sound clean01_vst_chk_273 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_274 (by omega) (by omega)
                else
                  if h : i < 26816 then
                    if h : i < 26737 then
                      checkRangeFast_sound clean01_vst_chk_275 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_276 (by omega) (by omega)
                  else
                    if h : i < 26950 then
                      checkRangeFast_sound clean01_vst_chk_277 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_278 (by omega) (by omega)
          else
            if h : i < 28650 then
              if h : i < 27728 then
                if h : i < 27333 then
                  if h : i < 27125 then
                    checkRangeFast_sound clean01_vst_chk_279 (by omega) (by omega)
                  else
                    if h : i < 27245 then
                      checkRangeFast_sound clean01_vst_chk_280 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_281 (by omega) (by omega)
                else
                  if h : i < 27524 then
                    if h : i < 27418 then
                      checkRangeFast_sound clean01_vst_chk_282 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_283 (by omega) (by omega)
                  else
                    if h : i < 27637 then
                      checkRangeFast_sound clean01_vst_chk_284 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_285 (by omega) (by omega)
              else
                if h : i < 28166 then
                  if h : i < 27928 then
                    if h : i < 27813 then
                      checkRangeFast_sound clean01_vst_chk_286 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_287 (by omega) (by omega)
                  else
                    if h : i < 28024 then
                      checkRangeFast_sound clean01_vst_chk_288 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_289 (by omega) (by omega)
                else
                  if h : i < 28408 then
                    if h : i < 28262 then
                      checkRangeFast_sound clean01_vst_chk_290 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_291 (by omega) (by omega)
                  else
                    if h : i < 28529 then
                      checkRangeFast_sound clean01_vst_chk_292 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_293 (by omega) (by omega)
            else
              if h : i < 29628 then
                if h : i < 29141 then
                  if h : i < 28903 then
                    if h : i < 28750 then
                      checkRangeFast_sound clean01_vst_chk_294 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_295 (by omega) (by omega)
                  else
                    if h : i < 29012 then
                      checkRangeFast_sound clean01_vst_chk_296 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_297 (by omega) (by omega)
                else
                  if h : i < 29402 then
                    if h : i < 29270 then
                      checkRangeFast_sound clean01_vst_chk_298 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_299 (by omega) (by omega)
                  else
                    if h : i < 29511 then
                      checkRangeFast_sound clean01_vst_chk_300 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_301 (by omega) (by omega)
              else
                if h : i < 30123 then
                  if h : i < 29854 then
                    if h : i < 29734 then
                      checkRangeFast_sound clean01_vst_chk_302 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_303 (by omega) (by omega)
                  else
                    if h : i < 29995 then
                      checkRangeFast_sound clean01_vst_chk_304 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_305 (by omega) (by omega)
                else
                  if h : i < 30377 then
                    if h : i < 30237 then
                      checkRangeFast_sound clean01_vst_chk_306 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_307 (by omega) (by omega)
                  else
                    if h : i < 30479 then
                      checkRangeFast_sound clean01_vst_chk_308 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_309 (by omega) (by omega)
        else
          if h : i < 33755 then
            if h : i < 32045 then
              if h : i < 31247 then
                if h : i < 30946 then
                  if h : i < 30731 then
                    checkRangeFast_sound clean01_vst_chk_310 (by omega) (by omega)
                  else
                    if h : i < 30848 then
                      checkRangeFast_sound clean01_vst_chk_311 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_312 (by omega) (by omega)
                else
                  if h : i < 31104 then
                    if h : i < 31018 then
                      checkRangeFast_sound clean01_vst_chk_313 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_314 (by omega) (by omega)
                  else
                    if h : i < 31160 then
                      checkRangeFast_sound clean01_vst_chk_315 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_316 (by omega) (by omega)
              else
                if h : i < 31630 then
                  if h : i < 31410 then
                    if h : i < 31329 then
                      checkRangeFast_sound clean01_vst_chk_317 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_318 (by omega) (by omega)
                  else
                    if h : i < 31505 then
                      checkRangeFast_sound clean01_vst_chk_319 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_320 (by omega) (by omega)
                else
                  if h : i < 31816 then
                    if h : i < 31721 then
                      checkRangeFast_sound clean01_vst_chk_321 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_322 (by omega) (by omega)
                  else
                    if h : i < 31932 then
                      checkRangeFast_sound clean01_vst_chk_323 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_324 (by omega) (by omega)
            else
              if h : i < 32894 then
                if h : i < 32486 then
                  if h : i < 32264 then
                    if h : i < 32128 then
                      checkRangeFast_sound clean01_vst_chk_325 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_326 (by omega) (by omega)
                  else
                    if h : i < 32381 then
                      checkRangeFast_sound clean01_vst_chk_327 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_328 (by omega) (by omega)
                else
                  if h : i < 32712 then
                    if h : i < 32567 then
                      checkRangeFast_sound clean01_vst_chk_329 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_330 (by omega) (by omega)
                  else
                    if h : i < 32804 then
                      checkRangeFast_sound clean01_vst_chk_331 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_332 (by omega) (by omega)
              else
                if h : i < 33387 then
                  if h : i < 33149 then
                    if h : i < 33030 then
                      checkRangeFast_sound clean01_vst_chk_333 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_334 (by omega) (by omega)
                  else
                    if h : i < 33273 then
                      checkRangeFast_sound clean01_vst_chk_335 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_336 (by omega) (by omega)
                else
                  if h : i < 33556 then
                    if h : i < 33478 then
                      checkRangeFast_sound clean01_vst_chk_337 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_338 (by omega) (by omega)
                  else
                    if h : i < 33651 then
                      checkRangeFast_sound clean01_vst_chk_339 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_340 (by omega) (by omega)
          else
            if h : i < 35485 then
              if h : i < 34490 then
                if h : i < 34030 then
                  if h : i < 33830 then
                    checkRangeFast_sound clean01_vst_chk_341 (by omega) (by omega)
                  else
                    if h : i < 33945 then
                      checkRangeFast_sound clean01_vst_chk_342 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_343 (by omega) (by omega)
                else
                  if h : i < 34261 then
                    if h : i < 34158 then
                      checkRangeFast_sound clean01_vst_chk_344 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_345 (by omega) (by omega)
                  else
                    if h : i < 34386 then
                      checkRangeFast_sound clean01_vst_chk_346 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_347 (by omega) (by omega)
              else
                if h : i < 35038 then
                  if h : i < 34754 then
                    if h : i < 34630 then
                      checkRangeFast_sound clean01_vst_chk_348 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_349 (by omega) (by omega)
                  else
                    if h : i < 34929 then
                      checkRangeFast_sound clean01_vst_chk_350 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_351 (by omega) (by omega)
                else
                  if h : i < 35254 then
                    if h : i < 35138 then
                      checkRangeFast_sound clean01_vst_chk_352 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_353 (by omega) (by omega)
                  else
                    if h : i < 35386 then
                      checkRangeFast_sound clean01_vst_chk_354 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_355 (by omega) (by omega)
            else
              if h : i < 36486 then
                if h : i < 35991 then
                  if h : i < 35733 then
                    if h : i < 35621 then
                      checkRangeFast_sound clean01_vst_chk_356 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_357 (by omega) (by omega)
                  else
                    if h : i < 35818 then
                      checkRangeFast_sound clean01_vst_chk_358 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_359 (by omega) (by omega)
                else
                  if h : i < 36209 then
                    if h : i < 36101 then
                      checkRangeFast_sound clean01_vst_chk_360 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_361 (by omega) (by omega)
                  else
                    if h : i < 36368 then
                      checkRangeFast_sound clean01_vst_chk_362 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_363 (by omega) (by omega)
              else
                if h : i < 36996 then
                  if h : i < 36716 then
                    if h : i < 36612 then
                      checkRangeFast_sound clean01_vst_chk_364 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_365 (by omega) (by omega)
                  else
                    if h : i < 36836 then
                      checkRangeFast_sound clean01_vst_chk_366 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_367 (by omega) (by omega)
                else
                  if h : i < 37215 then
                    if h : i < 37105 then
                      checkRangeFast_sound clean01_vst_chk_368 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_369 (by omega) (by omega)
                  else
                    if h : i < 37308 then
                      checkRangeFast_sound clean01_vst_chk_370 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_371 (by omega) (by omega)
      else
        if h : i < 44499 then
          if h : i < 41011 then
            if h : i < 39173 then
              if h : i < 38340 then
                if h : i < 37819 then
                  if h : i < 37580 then
                    checkRangeFast_sound clean01_vst_chk_372 (by omega) (by omega)
                  else
                    if h : i < 37683 then
                      checkRangeFast_sound clean01_vst_chk_373 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_374 (by omega) (by omega)
                else
                  if h : i < 38069 then
                    if h : i < 37920 then
                      checkRangeFast_sound clean01_vst_chk_375 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_376 (by omega) (by omega)
                  else
                    if h : i < 38202 then
                      checkRangeFast_sound clean01_vst_chk_377 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_378 (by omega) (by omega)
              else
                if h : i < 38724 then
                  if h : i < 38527 then
                    if h : i < 38439 then
                      checkRangeFast_sound clean01_vst_chk_379 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_380 (by omega) (by omega)
                  else
                    if h : i < 38616 then
                      checkRangeFast_sound clean01_vst_chk_381 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_382 (by omega) (by omega)
                else
                  if h : i < 38953 then
                    if h : i < 38813 then
                      checkRangeFast_sound clean01_vst_chk_383 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_384 (by omega) (by omega)
                  else
                    if h : i < 39048 then
                      checkRangeFast_sound clean01_vst_chk_385 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_386 (by omega) (by omega)
            else
              if h : i < 40070 then
                if h : i < 39630 then
                  if h : i < 39399 then
                    if h : i < 39284 then
                      checkRangeFast_sound clean01_vst_chk_387 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_388 (by omega) (by omega)
                  else
                    if h : i < 39538 then
                      checkRangeFast_sound clean01_vst_chk_389 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_390 (by omega) (by omega)
                else
                  if h : i < 39866 then
                    if h : i < 39721 then
                      checkRangeFast_sound clean01_vst_chk_391 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_392 (by omega) (by omega)
                  else
                    if h : i < 39979 then
                      checkRangeFast_sound clean01_vst_chk_393 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_394 (by omega) (by omega)
              else
                if h : i < 40531 then
                  if h : i < 40329 then
                    if h : i < 40228 then
                      checkRangeFast_sound clean01_vst_chk_395 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_396 (by omega) (by omega)
                  else
                    if h : i < 40420 then
                      checkRangeFast_sound clean01_vst_chk_397 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_398 (by omega) (by omega)
                else
                  if h : i < 40750 then
                    if h : i < 40641 then
                      checkRangeFast_sound clean01_vst_chk_399 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_400 (by omega) (by omega)
                  else
                    if h : i < 40897 then
                      checkRangeFast_sound clean01_vst_chk_401 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_402 (by omega) (by omega)
          else
            if h : i < 42816 then
              if h : i < 41914 then
                if h : i < 41433 then
                  if h : i < 41187 then
                    checkRangeFast_sound clean01_vst_chk_403 (by omega) (by omega)
                  else
                    if h : i < 41307 then
                      checkRangeFast_sound clean01_vst_chk_404 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_405 (by omega) (by omega)
                else
                  if h : i < 41647 then
                    if h : i < 41526 then
                      checkRangeFast_sound clean01_vst_chk_406 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_407 (by omega) (by omega)
                  else
                    if h : i < 41789 then
                      checkRangeFast_sound clean01_vst_chk_408 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_409 (by omega) (by omega)
              else
                if h : i < 42412 then
                  if h : i < 42159 then
                    if h : i < 42023 then
                      checkRangeFast_sound clean01_vst_chk_410 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_411 (by omega) (by omega)
                  else
                    if h : i < 42293 then
                      checkRangeFast_sound clean01_vst_chk_412 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_413 (by omega) (by omega)
                else
                  if h : i < 42632 then
                    if h : i < 42522 then
                      checkRangeFast_sound clean01_vst_chk_414 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_415 (by omega) (by omega)
                  else
                    if h : i < 42728 then
                      checkRangeFast_sound clean01_vst_chk_416 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_417 (by omega) (by omega)
            else
              if h : i < 43641 then
                if h : i < 43210 then
                  if h : i < 43018 then
                    if h : i < 42917 then
                      checkRangeFast_sound clean01_vst_chk_418 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_419 (by omega) (by omega)
                  else
                    if h : i < 43118 then
                      checkRangeFast_sound clean01_vst_chk_420 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_421 (by omega) (by omega)
                else
                  if h : i < 43384 then
                    if h : i < 43309 then
                      checkRangeFast_sound clean01_vst_chk_422 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_423 (by omega) (by omega)
                  else
                    if h : i < 43535 then
                      checkRangeFast_sound clean01_vst_chk_424 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_425 (by omega) (by omega)
              else
                if h : i < 44057 then
                  if h : i < 43811 then
                    if h : i < 43724 then
                      checkRangeFast_sound clean01_vst_chk_426 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_427 (by omega) (by omega)
                  else
                    if h : i < 43953 then
                      checkRangeFast_sound clean01_vst_chk_428 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_429 (by omega) (by omega)
                else
                  if h : i < 44228 then
                    if h : i < 44148 then
                      checkRangeFast_sound clean01_vst_chk_430 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_431 (by omega) (by omega)
                  else
                    if h : i < 44383 then
                      checkRangeFast_sound clean01_vst_chk_432 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_433 (by omega) (by omega)
        else
          if h : i < 47954 then
            if h : i < 46159 then
              if h : i < 45230 then
                if h : i < 44773 then
                  if h : i < 44594 then
                    checkRangeFast_sound clean01_vst_chk_434 (by omega) (by omega)
                  else
                    if h : i < 44693 then
                      checkRangeFast_sound clean01_vst_chk_435 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_436 (by omega) (by omega)
                else
                  if h : i < 45028 then
                    if h : i < 44921 then
                      checkRangeFast_sound clean01_vst_chk_437 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_438 (by omega) (by omega)
                  else
                    if h : i < 45136 then
                      checkRangeFast_sound clean01_vst_chk_439 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_440 (by omega) (by omega)
              else
                if h : i < 45684 then
                  if h : i < 45440 then
                    if h : i < 45307 then
                      checkRangeFast_sound clean01_vst_chk_441 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_442 (by omega) (by omega)
                  else
                    if h : i < 45570 then
                      checkRangeFast_sound clean01_vst_chk_443 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_444 (by omega) (by omega)
                else
                  if h : i < 45879 then
                    if h : i < 45789 then
                      checkRangeFast_sound clean01_vst_chk_445 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_446 (by omega) (by omega)
                  else
                    if h : i < 46052 then
                      checkRangeFast_sound clean01_vst_chk_447 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_448 (by omega) (by omega)
            else
              if h : i < 47113 then
                if h : i < 46638 then
                  if h : i < 46366 then
                    if h : i < 46260 then
                      checkRangeFast_sound clean01_vst_chk_449 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_450 (by omega) (by omega)
                  else
                    if h : i < 46538 then
                      checkRangeFast_sound clean01_vst_chk_451 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_452 (by omega) (by omega)
                else
                  if h : i < 46909 then
                    if h : i < 46765 then
                      checkRangeFast_sound clean01_vst_chk_453 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_454 (by omega) (by omega)
                  else
                    if h : i < 47006 then
                      checkRangeFast_sound clean01_vst_chk_455 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_456 (by omega) (by omega)
              else
                if h : i < 47505 then
                  if h : i < 47318 then
                    if h : i < 47212 then
                      checkRangeFast_sound clean01_vst_chk_457 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_458 (by omega) (by omega)
                  else
                    if h : i < 47411 then
                      checkRangeFast_sound clean01_vst_chk_459 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_460 (by omega) (by omega)
                else
                  if h : i < 47774 then
                    if h : i < 47666 then
                      checkRangeFast_sound clean01_vst_chk_461 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_462 (by omega) (by omega)
                  else
                    if h : i < 47866 then
                      checkRangeFast_sound clean01_vst_chk_463 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_464 (by omega) (by omega)
          else
            if h : i < 49829 then
              if h : i < 48893 then
                if h : i < 48420 then
                  if h : i < 48211 then
                    if h : i < 48102 then
                      checkRangeFast_sound clean01_vst_chk_465 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_466 (by omega) (by omega)
                  else
                    if h : i < 48333 then
                      checkRangeFast_sound clean01_vst_chk_467 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_468 (by omega) (by omega)
                else
                  if h : i < 48694 then
                    if h : i < 48526 then
                      checkRangeFast_sound clean01_vst_chk_469 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_470 (by omega) (by omega)
                  else
                    if h : i < 48791 then
                      checkRangeFast_sound clean01_vst_chk_471 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_472 (by omega) (by omega)
              else
                if h : i < 49414 then
                  if h : i < 49092 then
                    if h : i < 49009 then
                      checkRangeFast_sound clean01_vst_chk_473 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_474 (by omega) (by omega)
                  else
                    if h : i < 49284 then
                      checkRangeFast_sound clean01_vst_chk_475 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_476 (by omega) (by omega)
                else
                  if h : i < 49635 then
                    if h : i < 49525 then
                      checkRangeFast_sound clean01_vst_chk_477 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_478 (by omega) (by omega)
                  else
                    if h : i < 49733 then
                      checkRangeFast_sound clean01_vst_chk_479 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_480 (by omega) (by omega)
            else
              if h : i < 50909 then
                if h : i < 50376 then
                  if h : i < 50133 then
                    if h : i < 50028 then
                      checkRangeFast_sound clean01_vst_chk_481 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_482 (by omega) (by omega)
                  else
                    if h : i < 50258 then
                      checkRangeFast_sound clean01_vst_chk_483 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_484 (by omega) (by omega)
                else
                  if h : i < 50653 then
                    if h : i < 50471 then
                      checkRangeFast_sound clean01_vst_chk_485 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_486 (by omega) (by omega)
                  else
                    if h : i < 50780 then
                      checkRangeFast_sound clean01_vst_chk_487 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_488 (by omega) (by omega)
              else
                if h : i < 51397 then
                  if h : i < 51130 then
                    if h : i < 51039 then
                      checkRangeFast_sound clean01_vst_chk_489 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_490 (by omega) (by omega)
                  else
                    if h : i < 51264 then
                      checkRangeFast_sound clean01_vst_chk_491 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_492 (by omega) (by omega)
                else
                  if h : i < 51588 then
                    if h : i < 51510 then
                      checkRangeFast_sound clean01_vst_chk_493 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_494 (by omega) (by omega)
                  else
                    if h : i < 51754 then
                      checkRangeFast_sound clean01_vst_chk_495 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_496 (by omega) (by omega)
  else
    if h : i < 85351 then
      if h : i < 68152 then
        if h : i < 60133 then
          if h : i < 56090 then
            if h : i < 53875 then
              if h : i < 52832 then
                if h : i < 52275 then
                  if h : i < 52003 then
                    checkRangeFast_sound clean01_vst_chk_497 (by omega) (by omega)
                  else
                    if h : i < 52169 then
                      checkRangeFast_sound clean01_vst_chk_498 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_499 (by omega) (by omega)
                else
                  if h : i < 52550 then
                    if h : i < 52417 then
                      checkRangeFast_sound clean01_vst_chk_500 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_501 (by omega) (by omega)
                  else
                    if h : i < 52656 then
                      checkRangeFast_sound clean01_vst_chk_502 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_503 (by omega) (by omega)
              else
                if h : i < 53355 then
                  if h : i < 53078 then
                    if h : i < 52962 then
                      checkRangeFast_sound clean01_vst_chk_504 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_505 (by omega) (by omega)
                  else
                    if h : i < 53238 then
                      checkRangeFast_sound clean01_vst_chk_506 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_507 (by omega) (by omega)
                else
                  if h : i < 53632 then
                    if h : i < 53501 then
                      checkRangeFast_sound clean01_vst_chk_508 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_509 (by omega) (by omega)
                  else
                    if h : i < 53760 then
                      checkRangeFast_sound clean01_vst_chk_510 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_511 (by omega) (by omega)
            else
              if h : i < 54983 then
                if h : i < 54434 then
                  if h : i < 54184 then
                    if h : i < 54036 then
                      checkRangeFast_sound clean01_vst_chk_512 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_513 (by omega) (by omega)
                  else
                    if h : i < 54326 then
                      checkRangeFast_sound clean01_vst_chk_514 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_515 (by omega) (by omega)
                else
                  if h : i < 54738 then
                    if h : i < 54601 then
                      checkRangeFast_sound clean01_vst_chk_516 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_517 (by omega) (by omega)
                  else
                    if h : i < 54863 then
                      checkRangeFast_sound clean01_vst_chk_518 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_519 (by omega) (by omega)
              else
                if h : i < 55527 then
                  if h : i < 55282 then
                    if h : i < 55143 then
                      checkRangeFast_sound clean01_vst_chk_520 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_521 (by omega) (by omega)
                  else
                    if h : i < 55415 then
                      checkRangeFast_sound clean01_vst_chk_522 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_523 (by omega) (by omega)
                else
                  if h : i < 55824 then
                    if h : i < 55695 then
                      checkRangeFast_sound clean01_vst_chk_524 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_525 (by omega) (by omega)
                  else
                    if h : i < 55940 then
                      checkRangeFast_sound clean01_vst_chk_526 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_527 (by omega) (by omega)
          else
            if h : i < 57946 then
              if h : i < 56961 then
                if h : i < 56503 then
                  if h : i < 56212 then
                    checkRangeFast_sound clean01_vst_chk_528 (by omega) (by omega)
                  else
                    if h : i < 56376 then
                      checkRangeFast_sound clean01_vst_chk_529 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_530 (by omega) (by omega)
                else
                  if h : i < 56716 then
                    if h : i < 56619 then
                      checkRangeFast_sound clean01_vst_chk_531 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_532 (by omega) (by omega)
                  else
                    if h : i < 56844 then
                      checkRangeFast_sound clean01_vst_chk_533 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_534 (by omega) (by omega)
              else
                if h : i < 57460 then
                  if h : i < 57216 then
                    if h : i < 57066 then
                      checkRangeFast_sound clean01_vst_chk_535 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_536 (by omega) (by omega)
                  else
                    if h : i < 57319 then
                      checkRangeFast_sound clean01_vst_chk_537 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_538 (by omega) (by omega)
                else
                  if h : i < 57669 then
                    if h : i < 57574 then
                      checkRangeFast_sound clean01_vst_chk_539 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_540 (by omega) (by omega)
                  else
                    if h : i < 57836 then
                      checkRangeFast_sound clean01_vst_chk_541 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_542 (by omega) (by omega)
            else
              if h : i < 59053 then
                if h : i < 58504 then
                  if h : i < 58207 then
                    if h : i < 58086 then
                      checkRangeFast_sound clean01_vst_chk_543 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_544 (by omega) (by omega)
                  else
                    if h : i < 58356 then
                      checkRangeFast_sound clean01_vst_chk_545 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_546 (by omega) (by omega)
                else
                  if h : i < 58782 then
                    if h : i < 58634 then
                      checkRangeFast_sound clean01_vst_chk_547 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_548 (by omega) (by omega)
                  else
                    if h : i < 58904 then
                      checkRangeFast_sound clean01_vst_chk_549 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_550 (by omega) (by omega)
              else
                if h : i < 59554 then
                  if h : i < 59320 then
                    if h : i < 59175 then
                      checkRangeFast_sound clean01_vst_chk_551 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_552 (by omega) (by omega)
                  else
                    if h : i < 59443 then
                      checkRangeFast_sound clean01_vst_chk_553 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_554 (by omega) (by omega)
                else
                  if h : i < 59849 then
                    if h : i < 59721 then
                      checkRangeFast_sound clean01_vst_chk_555 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_556 (by omega) (by omega)
                  else
                    if h : i < 59954 then
                      checkRangeFast_sound clean01_vst_chk_557 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_558 (by omega) (by omega)
        else
          if h : i < 64258 then
            if h : i < 62225 then
              if h : i < 61136 then
                if h : i < 60569 then
                  if h : i < 60275 then
                    checkRangeFast_sound clean01_vst_chk_559 (by omega) (by omega)
                  else
                    if h : i < 60377 then
                      checkRangeFast_sound clean01_vst_chk_560 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_561 (by omega) (by omega)
                else
                  if h : i < 60849 then
                    if h : i < 60716 then
                      checkRangeFast_sound clean01_vst_chk_562 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_563 (by omega) (by omega)
                  else
                    if h : i < 61014 then
                      checkRangeFast_sound clean01_vst_chk_564 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_565 (by omega) (by omega)
              else
                if h : i < 61652 then
                  if h : i < 61391 then
                    if h : i < 61276 then
                      checkRangeFast_sound clean01_vst_chk_566 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_567 (by omega) (by omega)
                  else
                    if h : i < 61520 then
                      checkRangeFast_sound clean01_vst_chk_568 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_569 (by omega) (by omega)
                else
                  if h : i < 61932 then
                    if h : i < 61787 then
                      checkRangeFast_sound clean01_vst_chk_570 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_571 (by omega) (by omega)
                  else
                    if h : i < 62076 then
                      checkRangeFast_sound clean01_vst_chk_572 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_573 (by omega) (by omega)
            else
              if h : i < 63235 then
                if h : i < 62745 then
                  if h : i < 62470 then
                    if h : i < 62340 then
                      checkRangeFast_sound clean01_vst_chk_574 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_575 (by omega) (by omega)
                  else
                    if h : i < 62607 then
                      checkRangeFast_sound clean01_vst_chk_576 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_577 (by omega) (by omega)
                else
                  if h : i < 62988 then
                    if h : i < 62868 then
                      checkRangeFast_sound clean01_vst_chk_578 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_579 (by omega) (by omega)
                  else
                    if h : i < 63124 then
                      checkRangeFast_sound clean01_vst_chk_580 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_581 (by omega) (by omega)
              else
                if h : i < 63743 then
                  if h : i < 63492 then
                    if h : i < 63333 then
                      checkRangeFast_sound clean01_vst_chk_582 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_583 (by omega) (by omega)
                  else
                    if h : i < 63590 then
                      checkRangeFast_sound clean01_vst_chk_584 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_585 (by omega) (by omega)
                else
                  if h : i < 64024 then
                    if h : i < 63859 then
                      checkRangeFast_sound clean01_vst_chk_586 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_587 (by omega) (by omega)
                  else
                    if h : i < 64136 then
                      checkRangeFast_sound clean01_vst_chk_588 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_589 (by omega) (by omega)
          else
            if h : i < 66125 then
              if h : i < 65111 then
                if h : i < 64634 then
                  if h : i < 64379 then
                    checkRangeFast_sound clean01_vst_chk_590 (by omega) (by omega)
                  else
                    if h : i < 64506 then
                      checkRangeFast_sound clean01_vst_chk_591 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_592 (by omega) (by omega)
                else
                  if h : i < 64890 then
                    if h : i < 64751 then
                      checkRangeFast_sound clean01_vst_chk_593 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_594 (by omega) (by omega)
                  else
                    if h : i < 64990 then
                      checkRangeFast_sound clean01_vst_chk_595 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_596 (by omega) (by omega)
              else
                if h : i < 65627 then
                  if h : i < 65366 then
                    if h : i < 65229 then
                      checkRangeFast_sound clean01_vst_chk_597 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_598 (by omega) (by omega)
                  else
                    if h : i < 65489 then
                      checkRangeFast_sound clean01_vst_chk_599 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_600 (by omega) (by omega)
                else
                  if h : i < 65895 then
                    if h : i < 65753 then
                      checkRangeFast_sound clean01_vst_chk_601 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_602 (by omega) (by omega)
                  else
                    if h : i < 66016 then
                      checkRangeFast_sound clean01_vst_chk_603 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_604 (by omega) (by omega)
            else
              if h : i < 67109 then
                if h : i < 66603 then
                  if h : i < 66369 then
                    if h : i < 66239 then
                      checkRangeFast_sound clean01_vst_chk_605 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_606 (by omega) (by omega)
                  else
                    if h : i < 66494 then
                      checkRangeFast_sound clean01_vst_chk_607 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_608 (by omega) (by omega)
                else
                  if h : i < 66864 then
                    if h : i < 66732 then
                      checkRangeFast_sound clean01_vst_chk_609 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_610 (by omega) (by omega)
                  else
                    if h : i < 66965 then
                      checkRangeFast_sound clean01_vst_chk_611 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_612 (by omega) (by omega)
              else
                if h : i < 67613 then
                  if h : i < 67342 then
                    if h : i < 67233 then
                      checkRangeFast_sound clean01_vst_chk_613 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_614 (by omega) (by omega)
                  else
                    if h : i < 67495 then
                      checkRangeFast_sound clean01_vst_chk_615 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_616 (by omega) (by omega)
                else
                  if h : i < 67867 then
                    if h : i < 67748 then
                      checkRangeFast_sound clean01_vst_chk_617 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_618 (by omega) (by omega)
                  else
                    if h : i < 68028 then
                      checkRangeFast_sound clean01_vst_chk_619 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_620 (by omega) (by omega)
      else
        if h : i < 76553 then
          if h : i < 72329 then
            if h : i < 70208 then
              if h : i < 69074 then
                if h : i < 68544 then
                  if h : i < 68302 then
                    checkRangeFast_sound clean01_vst_chk_621 (by omega) (by omega)
                  else
                    if h : i < 68421 then
                      checkRangeFast_sound clean01_vst_chk_622 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_623 (by omega) (by omega)
                else
                  if h : i < 68803 then
                    if h : i < 68678 then
                      checkRangeFast_sound clean01_vst_chk_624 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_625 (by omega) (by omega)
                  else
                    if h : i < 68937 then
                      checkRangeFast_sound clean01_vst_chk_626 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_627 (by omega) (by omega)
              else
                if h : i < 69598 then
                  if h : i < 69356 then
                    if h : i < 69189 then
                      checkRangeFast_sound clean01_vst_chk_628 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_629 (by omega) (by omega)
                  else
                    if h : i < 69487 then
                      checkRangeFast_sound clean01_vst_chk_630 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_631 (by omega) (by omega)
                else
                  if h : i < 69911 then
                    if h : i < 69776 then
                      checkRangeFast_sound clean01_vst_chk_632 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_633 (by omega) (by omega)
                  else
                    if h : i < 70052 then
                      checkRangeFast_sound clean01_vst_chk_634 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_635 (by omega) (by omega)
            else
              if h : i < 71254 then
                if h : i < 70738 then
                  if h : i < 70477 then
                    if h : i < 70323 then
                      checkRangeFast_sound clean01_vst_chk_636 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_637 (by omega) (by omega)
                  else
                    if h : i < 70606 then
                      checkRangeFast_sound clean01_vst_chk_638 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_639 (by omega) (by omega)
                else
                  if h : i < 71018 then
                    if h : i < 70902 then
                      checkRangeFast_sound clean01_vst_chk_640 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_641 (by omega) (by omega)
                  else
                    if h : i < 71141 then
                      checkRangeFast_sound clean01_vst_chk_642 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_643 (by omega) (by omega)
              else
                if h : i < 71779 then
                  if h : i < 71512 then
                    if h : i < 71381 then
                      checkRangeFast_sound clean01_vst_chk_644 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_645 (by omega) (by omega)
                  else
                    if h : i < 71629 then
                      checkRangeFast_sound clean01_vst_chk_646 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_647 (by omega) (by omega)
                else
                  if h : i < 72040 then
                    if h : i < 71893 then
                      checkRangeFast_sound clean01_vst_chk_648 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_649 (by omega) (by omega)
                  else
                    if h : i < 72166 then
                      checkRangeFast_sound clean01_vst_chk_650 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_651 (by omega) (by omega)
          else
            if h : i < 74345 then
              if h : i < 73282 then
                if h : i < 72739 then
                  if h : i < 72454 then
                    checkRangeFast_sound clean01_vst_chk_652 (by omega) (by omega)
                  else
                    if h : i < 72590 then
                      checkRangeFast_sound clean01_vst_chk_653 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_654 (by omega) (by omega)
                else
                  if h : i < 73004 then
                    if h : i < 72884 then
                      checkRangeFast_sound clean01_vst_chk_655 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_656 (by omega) (by omega)
                  else
                    if h : i < 73150 then
                      checkRangeFast_sound clean01_vst_chk_657 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_658 (by omega) (by omega)
              else
                if h : i < 73768 then
                  if h : i < 73525 then
                    if h : i < 73398 then
                      checkRangeFast_sound clean01_vst_chk_659 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_660 (by omega) (by omega)
                  else
                    if h : i < 73649 then
                      checkRangeFast_sound clean01_vst_chk_661 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_662 (by omega) (by omega)
                else
                  if h : i < 74063 then
                    if h : i < 73925 then
                      checkRangeFast_sound clean01_vst_chk_663 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_664 (by omega) (by omega)
                  else
                    if h : i < 74219 then
                      checkRangeFast_sound clean01_vst_chk_665 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_666 (by omega) (by omega)
            else
              if h : i < 75493 then
                if h : i < 74927 then
                  if h : i < 74616 then
                    if h : i < 74490 then
                      checkRangeFast_sound clean01_vst_chk_667 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_668 (by omega) (by omega)
                  else
                    if h : i < 74772 then
                      checkRangeFast_sound clean01_vst_chk_669 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_670 (by omega) (by omega)
                else
                  if h : i < 75210 then
                    if h : i < 75054 then
                      checkRangeFast_sound clean01_vst_chk_671 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_672 (by omega) (by omega)
                  else
                    if h : i < 75353 then
                      checkRangeFast_sound clean01_vst_chk_673 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_674 (by omega) (by omega)
              else
                if h : i < 76022 then
                  if h : i < 75764 then
                    if h : i < 75612 then
                      checkRangeFast_sound clean01_vst_chk_675 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_676 (by omega) (by omega)
                  else
                    if h : i < 75895 then
                      checkRangeFast_sound clean01_vst_chk_677 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_678 (by omega) (by omega)
                else
                  if h : i < 76274 then
                    if h : i < 76161 then
                      checkRangeFast_sound clean01_vst_chk_679 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_680 (by omega) (by omega)
                  else
                    if h : i < 76442 then
                      checkRangeFast_sound clean01_vst_chk_681 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_682 (by omega) (by omega)
        else
          if h : i < 80804 then
            if h : i < 78620 then
              if h : i < 77572 then
                if h : i < 76989 then
                  if h : i < 76711 then
                    checkRangeFast_sound clean01_vst_chk_683 (by omega) (by omega)
                  else
                    if h : i < 76859 then
                      checkRangeFast_sound clean01_vst_chk_684 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_685 (by omega) (by omega)
                else
                  if h : i < 77296 then
                    if h : i < 77127 then
                      checkRangeFast_sound clean01_vst_chk_686 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_687 (by omega) (by omega)
                  else
                    if h : i < 77430 then
                      checkRangeFast_sound clean01_vst_chk_688 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_689 (by omega) (by omega)
              else
                if h : i < 78081 then
                  if h : i < 77841 then
                    if h : i < 77690 then
                      checkRangeFast_sound clean01_vst_chk_690 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_691 (by omega) (by omega)
                  else
                    if h : i < 77957 then
                      checkRangeFast_sound clean01_vst_chk_692 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_693 (by omega) (by omega)
                else
                  if h : i < 78356 then
                    if h : i < 78219 then
                      checkRangeFast_sound clean01_vst_chk_694 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_695 (by omega) (by omega)
                  else
                    if h : i < 78478 then
                      checkRangeFast_sound clean01_vst_chk_696 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_697 (by omega) (by omega)
            else
              if h : i < 79671 then
                if h : i < 79139 then
                  if h : i < 78877 then
                    if h : i < 78727 then
                      checkRangeFast_sound clean01_vst_chk_698 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_699 (by omega) (by omega)
                  else
                    if h : i < 79002 then
                      checkRangeFast_sound clean01_vst_chk_700 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_701 (by omega) (by omega)
                else
                  if h : i < 79403 then
                    if h : i < 79267 then
                      checkRangeFast_sound clean01_vst_chk_702 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_703 (by omega) (by omega)
                  else
                    if h : i < 79535 then
                      checkRangeFast_sound clean01_vst_chk_704 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_705 (by omega) (by omega)
              else
                if h : i < 80250 then
                  if h : i < 79973 then
                    if h : i < 79829 then
                      checkRangeFast_sound clean01_vst_chk_706 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_707 (by omega) (by omega)
                  else
                    if h : i < 80106 then
                      checkRangeFast_sound clean01_vst_chk_708 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_709 (by omega) (by omega)
                else
                  if h : i < 80525 then
                    if h : i < 80381 then
                      checkRangeFast_sound clean01_vst_chk_710 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_711 (by omega) (by omega)
                  else
                    if h : i < 80661 then
                      checkRangeFast_sound clean01_vst_chk_712 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_713 (by omega) (by omega)
          else
            if h : i < 83152 then
              if h : i < 81941 then
                if h : i < 81347 then
                  if h : i < 81078 then
                    if h : i < 80941 then
                      checkRangeFast_sound clean01_vst_chk_714 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_715 (by omega) (by omega)
                  else
                    if h : i < 81217 then
                      checkRangeFast_sound clean01_vst_chk_716 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_717 (by omega) (by omega)
                else
                  if h : i < 81617 then
                    if h : i < 81495 then
                      checkRangeFast_sound clean01_vst_chk_718 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_719 (by omega) (by omega)
                  else
                    if h : i < 81785 then
                      checkRangeFast_sound clean01_vst_chk_720 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_721 (by omega) (by omega)
              else
                if h : i < 82515 then
                  if h : i < 82217 then
                    if h : i < 82078 then
                      checkRangeFast_sound clean01_vst_chk_722 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_723 (by omega) (by omega)
                  else
                    if h : i < 82356 then
                      checkRangeFast_sound clean01_vst_chk_724 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_725 (by omega) (by omega)
                else
                  if h : i < 82825 then
                    if h : i < 82667 then
                      checkRangeFast_sound clean01_vst_chk_726 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_727 (by omega) (by omega)
                  else
                    if h : i < 82972 then
                      checkRangeFast_sound clean01_vst_chk_728 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_729 (by omega) (by omega)
            else
              if h : i < 84252 then
                if h : i < 83708 then
                  if h : i < 83433 then
                    if h : i < 83284 then
                      checkRangeFast_sound clean01_vst_chk_730 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_731 (by omega) (by omega)
                  else
                    if h : i < 83574 then
                      checkRangeFast_sound clean01_vst_chk_732 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_733 (by omega) (by omega)
                else
                  if h : i < 83971 then
                    if h : i < 83836 then
                      checkRangeFast_sound clean01_vst_chk_734 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_735 (by omega) (by omega)
                  else
                    if h : i < 84117 then
                      checkRangeFast_sound clean01_vst_chk_736 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_737 (by omega) (by omega)
              else
                if h : i < 84780 then
                  if h : i < 84499 then
                    if h : i < 84374 then
                      checkRangeFast_sound clean01_vst_chk_738 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_739 (by omega) (by omega)
                  else
                    if h : i < 84642 then
                      checkRangeFast_sound clean01_vst_chk_740 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_741 (by omega) (by omega)
                else
                  if h : i < 85045 then
                    if h : i < 84922 then
                      checkRangeFast_sound clean01_vst_chk_742 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_743 (by omega) (by omega)
                  else
                    if h : i < 85223 then
                      checkRangeFast_sound clean01_vst_chk_744 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_745 (by omega) (by omega)
    else
      if h : i < 103469 then
        if h : i < 94457 then
          if h : i < 89960 then
            if h : i < 87657 then
              if h : i < 86505 then
                if h : i < 85879 then
                  if h : i < 85533 then
                    checkRangeFast_sound clean01_vst_chk_746 (by omega) (by omega)
                  else
                    if h : i < 85713 then
                      checkRangeFast_sound clean01_vst_chk_747 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_748 (by omega) (by omega)
                else
                  if h : i < 86227 then
                    if h : i < 86062 then
                      checkRangeFast_sound clean01_vst_chk_749 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_750 (by omega) (by omega)
                  else
                    if h : i < 86369 then
                      checkRangeFast_sound clean01_vst_chk_751 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_752 (by omega) (by omega)
              else
                if h : i < 87083 then
                  if h : i < 86804 then
                    if h : i < 86647 then
                      checkRangeFast_sound clean01_vst_chk_753 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_754 (by omega) (by omega)
                  else
                    if h : i < 86946 then
                      checkRangeFast_sound clean01_vst_chk_755 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_756 (by omega) (by omega)
                else
                  if h : i < 87367 then
                    if h : i < 87225 then
                      checkRangeFast_sound clean01_vst_chk_757 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_758 (by omega) (by omega)
                  else
                    if h : i < 87516 then
                      checkRangeFast_sound clean01_vst_chk_759 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_760 (by omega) (by omega)
            else
              if h : i < 88833 then
                if h : i < 88230 then
                  if h : i < 87939 then
                    if h : i < 87803 then
                      checkRangeFast_sound clean01_vst_chk_761 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_762 (by omega) (by omega)
                  else
                    if h : i < 88072 then
                      checkRangeFast_sound clean01_vst_chk_763 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_764 (by omega) (by omega)
                else
                  if h : i < 88520 then
                    if h : i < 88371 then
                      checkRangeFast_sound clean01_vst_chk_765 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_766 (by omega) (by omega)
                  else
                    if h : i < 88687 then
                      checkRangeFast_sound clean01_vst_chk_767 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_768 (by omega) (by omega)
              else
                if h : i < 89410 then
                  if h : i < 89124 then
                    if h : i < 88987 then
                      checkRangeFast_sound clean01_vst_chk_769 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_770 (by omega) (by omega)
                  else
                    if h : i < 89269 then
                      checkRangeFast_sound clean01_vst_chk_771 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_772 (by omega) (by omega)
                else
                  if h : i < 89675 then
                    if h : i < 89544 then
                      checkRangeFast_sound clean01_vst_chk_773 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_774 (by omega) (by omega)
                  else
                    if h : i < 89833 then
                      checkRangeFast_sound clean01_vst_chk_775 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_776 (by omega) (by omega)
          else
            if h : i < 92125 then
              if h : i < 90971 then
                if h : i < 90427 then
                  if h : i < 90120 then
                    checkRangeFast_sound clean01_vst_chk_777 (by omega) (by omega)
                  else
                    if h : i < 90288 then
                      checkRangeFast_sound clean01_vst_chk_778 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_779 (by omega) (by omega)
                else
                  if h : i < 90696 then
                    if h : i < 90561 then
                      checkRangeFast_sound clean01_vst_chk_780 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_781 (by omega) (by omega)
                  else
                    if h : i < 90854 then
                      checkRangeFast_sound clean01_vst_chk_782 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_783 (by omega) (by omega)
              else
                if h : i < 91588 then
                  if h : i < 91304 then
                    if h : i < 91149 then
                      checkRangeFast_sound clean01_vst_chk_784 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_785 (by omega) (by omega)
                  else
                    if h : i < 91442 then
                      checkRangeFast_sound clean01_vst_chk_786 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_787 (by omega) (by omega)
                else
                  if h : i < 91873 then
                    if h : i < 91726 then
                      checkRangeFast_sound clean01_vst_chk_788 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_789 (by omega) (by omega)
                  else
                    if h : i < 92011 then
                      checkRangeFast_sound clean01_vst_chk_790 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_791 (by omega) (by omega)
            else
              if h : i < 93275 then
                if h : i < 92723 then
                  if h : i < 92427 then
                    if h : i < 92282 then
                      checkRangeFast_sound clean01_vst_chk_792 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_793 (by omega) (by omega)
                  else
                    if h : i < 92571 then
                      checkRangeFast_sound clean01_vst_chk_794 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_795 (by omega) (by omega)
                else
                  if h : i < 92990 then
                    if h : i < 92855 then
                      checkRangeFast_sound clean01_vst_chk_796 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_797 (by omega) (by omega)
                  else
                    if h : i < 93125 then
                      checkRangeFast_sound clean01_vst_chk_798 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_799 (by omega) (by omega)
              else
                if h : i < 93877 then
                  if h : i < 93581 then
                    if h : i < 93431 then
                      checkRangeFast_sound clean01_vst_chk_800 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_801 (by omega) (by omega)
                  else
                    if h : i < 93728 then
                      checkRangeFast_sound clean01_vst_chk_802 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_803 (by omega) (by omega)
                else
                  if h : i < 94174 then
                    if h : i < 94027 then
                      checkRangeFast_sound clean01_vst_chk_804 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_805 (by omega) (by omega)
                  else
                    if h : i < 94310 then
                      checkRangeFast_sound clean01_vst_chk_806 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_807 (by omega) (by omega)
        else
          if h : i < 99112 then
            if h : i < 96581 then
              if h : i < 95467 then
                if h : i < 94913 then
                  if h : i < 94611 then
                    checkRangeFast_sound clean01_vst_chk_808 (by omega) (by omega)
                  else
                    if h : i < 94731 then
                      checkRangeFast_sound clean01_vst_chk_809 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_810 (by omega) (by omega)
                else
                  if h : i < 95189 then
                    if h : i < 95055 then
                      checkRangeFast_sound clean01_vst_chk_811 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_812 (by omega) (by omega)
                  else
                    if h : i < 95337 then
                      checkRangeFast_sound clean01_vst_chk_813 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_814 (by omega) (by omega)
              else
                if h : i < 96043 then
                  if h : i < 95761 then
                    if h : i < 95624 then
                      checkRangeFast_sound clean01_vst_chk_815 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_816 (by omega) (by omega)
                  else
                    if h : i < 95915 then
                      checkRangeFast_sound clean01_vst_chk_817 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_818 (by omega) (by omega)
                else
                  if h : i < 96313 then
                    if h : i < 96193 then
                      checkRangeFast_sound clean01_vst_chk_819 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_820 (by omega) (by omega)
                  else
                    if h : i < 96451 then
                      checkRangeFast_sound clean01_vst_chk_821 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_822 (by omega) (by omega)
            else
              if h : i < 97887 then
                if h : i < 97295 then
                  if h : i < 97000 then
                    if h : i < 96844 then
                      checkRangeFast_sound clean01_vst_chk_823 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_824 (by omega) (by omega)
                  else
                    if h : i < 97148 then
                      checkRangeFast_sound clean01_vst_chk_825 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_826 (by omega) (by omega)
                else
                  if h : i < 97569 then
                    if h : i < 97438 then
                      checkRangeFast_sound clean01_vst_chk_827 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_828 (by omega) (by omega)
                  else
                    if h : i < 97732 then
                      checkRangeFast_sound clean01_vst_chk_829 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_830 (by omega) (by omega)
              else
                if h : i < 98493 then
                  if h : i < 98177 then
                    if h : i < 98021 then
                      checkRangeFast_sound clean01_vst_chk_831 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_832 (by omega) (by omega)
                  else
                    if h : i < 98313 then
                      checkRangeFast_sound clean01_vst_chk_833 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_834 (by omega) (by omega)
                else
                  if h : i < 98844 then
                    if h : i < 98655 then
                      checkRangeFast_sound clean01_vst_chk_835 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_836 (by omega) (by omega)
                  else
                    if h : i < 98977 then
                      checkRangeFast_sound clean01_vst_chk_837 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_838 (by omega) (by omega)
          else
            if h : i < 101167 then
              if h : i < 100162 then
                if h : i < 99567 then
                  if h : i < 99259 then
                    checkRangeFast_sound clean01_vst_chk_839 (by omega) (by omega)
                  else
                    if h : i < 99406 then
                      checkRangeFast_sound clean01_vst_chk_840 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_841 (by omega) (by omega)
                else
                  if h : i < 99851 then
                    if h : i < 99709 then
                      checkRangeFast_sound clean01_vst_chk_842 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_843 (by omega) (by omega)
                  else
                    if h : i < 100007 then
                      checkRangeFast_sound clean01_vst_chk_844 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_845 (by omega) (by omega)
              else
                if h : i < 100679 then
                  if h : i < 100474 then
                    if h : i < 100318 then
                      checkRangeFast_sound clean01_vst_chk_846 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_847 (by omega) (by omega)
                  else
                    if h : i < 100573 then
                      checkRangeFast_sound clean01_vst_chk_848 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_849 (by omega) (by omega)
                else
                  if h : i < 100938 then
                    if h : i < 100809 then
                      checkRangeFast_sound clean01_vst_chk_850 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_851 (by omega) (by omega)
                  else
                    if h : i < 101044 then
                      checkRangeFast_sound clean01_vst_chk_852 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_853 (by omega) (by omega)
            else
              if h : i < 102315 then
                if h : i < 101702 then
                  if h : i < 101409 then
                    if h : i < 101269 then
                      checkRangeFast_sound clean01_vst_chk_854 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_855 (by omega) (by omega)
                  else
                    if h : i < 101518 then
                      checkRangeFast_sound clean01_vst_chk_856 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_857 (by omega) (by omega)
                else
                  if h : i < 102052 then
                    if h : i < 101909 then
                      checkRangeFast_sound clean01_vst_chk_858 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_859 (by omega) (by omega)
                  else
                    if h : i < 102186 then
                      checkRangeFast_sound clean01_vst_chk_860 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_861 (by omega) (by omega)
              else
                if h : i < 102881 then
                  if h : i < 102584 then
                    if h : i < 102450 then
                      checkRangeFast_sound clean01_vst_chk_862 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_863 (by omega) (by omega)
                  else
                    if h : i < 102714 then
                      checkRangeFast_sound clean01_vst_chk_864 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_865 (by omega) (by omega)
                else
                  if h : i < 103138 then
                    if h : i < 103011 then
                      checkRangeFast_sound clean01_vst_chk_866 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_867 (by omega) (by omega)
                  else
                    if h : i < 103286 then
                      checkRangeFast_sound clean01_vst_chk_868 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_869 (by omega) (by omega)
      else
        if h : i < 112558 then
          if h : i < 107989 then
            if h : i < 105623 then
              if h : i < 104427 then
                if h : i < 103873 then
                  if h : i < 103611 then
                    checkRangeFast_sound clean01_vst_chk_870 (by omega) (by omega)
                  else
                    if h : i < 103733 then
                      checkRangeFast_sound clean01_vst_chk_871 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_872 (by omega) (by omega)
                else
                  if h : i < 104154 then
                    if h : i < 104015 then
                      checkRangeFast_sound clean01_vst_chk_873 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_874 (by omega) (by omega)
                  else
                    if h : i < 104294 then
                      checkRangeFast_sound clean01_vst_chk_875 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_876 (by omega) (by omega)
              else
                if h : i < 105047 then
                  if h : i < 104782 then
                    if h : i < 104576 then
                      checkRangeFast_sound clean01_vst_chk_877 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_878 (by omega) (by omega)
                  else
                    if h : i < 104913 then
                      checkRangeFast_sound clean01_vst_chk_879 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_880 (by omega) (by omega)
                else
                  if h : i < 105330 then
                    if h : i < 105187 then
                      checkRangeFast_sound clean01_vst_chk_881 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_882 (by omega) (by omega)
                  else
                    if h : i < 105477 then
                      checkRangeFast_sound clean01_vst_chk_883 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_884 (by omega) (by omega)
            else
              if h : i < 106823 then
                if h : i < 106216 then
                  if h : i < 105917 then
                    if h : i < 105779 then
                      checkRangeFast_sound clean01_vst_chk_885 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_886 (by omega) (by omega)
                  else
                    if h : i < 106053 then
                      checkRangeFast_sound clean01_vst_chk_887 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_888 (by omega) (by omega)
                else
                  if h : i < 106544 then
                    if h : i < 106358 then
                      checkRangeFast_sound clean01_vst_chk_889 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_890 (by omega) (by omega)
                  else
                    if h : i < 106684 then
                      checkRangeFast_sound clean01_vst_chk_891 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_892 (by omega) (by omega)
              else
                if h : i < 107375 then
                  if h : i < 107092 then
                    if h : i < 106959 then
                      checkRangeFast_sound clean01_vst_chk_893 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_894 (by omega) (by omega)
                  else
                    if h : i < 107228 then
                      checkRangeFast_sound clean01_vst_chk_895 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_896 (by omega) (by omega)
                else
                  if h : i < 107702 then
                    if h : i < 107534 then
                      checkRangeFast_sound clean01_vst_chk_897 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_898 (by omega) (by omega)
                  else
                    if h : i < 107847 then
                      checkRangeFast_sound clean01_vst_chk_899 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_900 (by omega) (by omega)
          else
            if h : i < 110189 then
              if h : i < 109021 then
                if h : i < 108428 then
                  if h : i < 108144 then
                    checkRangeFast_sound clean01_vst_chk_901 (by omega) (by omega)
                  else
                    if h : i < 108280 then
                      checkRangeFast_sound clean01_vst_chk_902 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_903 (by omega) (by omega)
                else
                  if h : i < 108734 then
                    if h : i < 108578 then
                      checkRangeFast_sound clean01_vst_chk_904 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_905 (by omega) (by omega)
                  else
                    if h : i < 108878 then
                      checkRangeFast_sound clean01_vst_chk_906 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_907 (by omega) (by omega)
              else
                if h : i < 109592 then
                  if h : i < 109312 then
                    if h : i < 109166 then
                      checkRangeFast_sound clean01_vst_chk_908 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_909 (by omega) (by omega)
                  else
                    if h : i < 109441 then
                      checkRangeFast_sound clean01_vst_chk_910 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_911 (by omega) (by omega)
                else
                  if h : i < 109908 then
                    if h : i < 109738 then
                      checkRangeFast_sound clean01_vst_chk_912 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_913 (by omega) (by omega)
                  else
                    if h : i < 110069 then
                      checkRangeFast_sound clean01_vst_chk_914 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_915 (by omega) (by omega)
            else
              if h : i < 111377 then
                if h : i < 110793 then
                  if h : i < 110511 then
                    if h : i < 110361 then
                      checkRangeFast_sound clean01_vst_chk_916 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_917 (by omega) (by omega)
                  else
                    if h : i < 110641 then
                      checkRangeFast_sound clean01_vst_chk_918 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_919 (by omega) (by omega)
                else
                  if h : i < 111090 then
                    if h : i < 110950 then
                      checkRangeFast_sound clean01_vst_chk_920 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_921 (by omega) (by omega)
                  else
                    if h : i < 111232 then
                      checkRangeFast_sound clean01_vst_chk_922 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_923 (by omega) (by omega)
              else
                if h : i < 111964 then
                  if h : i < 111678 then
                    if h : i < 111524 then
                      checkRangeFast_sound clean01_vst_chk_924 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_925 (by omega) (by omega)
                  else
                    if h : i < 111823 then
                      checkRangeFast_sound clean01_vst_chk_926 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_927 (by omega) (by omega)
                else
                  if h : i < 112277 then
                    if h : i < 112122 then
                      checkRangeFast_sound clean01_vst_chk_928 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_929 (by omega) (by omega)
                  else
                    if h : i < 112427 then
                      checkRangeFast_sound clean01_vst_chk_930 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_931 (by omega) (by omega)
        else
          if h : i < 117098 then
            if h : i < 114711 then
              if h : i < 113522 then
                if h : i < 112946 then
                  if h : i < 112676 then
                    checkRangeFast_sound clean01_vst_chk_932 (by omega) (by omega)
                  else
                    if h : i < 112811 then
                      checkRangeFast_sound clean01_vst_chk_933 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_934 (by omega) (by omega)
                else
                  if h : i < 113240 then
                    if h : i < 113085 then
                      checkRangeFast_sound clean01_vst_chk_935 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_936 (by omega) (by omega)
                  else
                    if h : i < 113378 then
                      checkRangeFast_sound clean01_vst_chk_937 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_938 (by omega) (by omega)
              else
                if h : i < 114104 then
                  if h : i < 113816 then
                    if h : i < 113663 then
                      checkRangeFast_sound clean01_vst_chk_939 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_940 (by omega) (by omega)
                  else
                    if h : i < 113961 then
                      checkRangeFast_sound clean01_vst_chk_941 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_942 (by omega) (by omega)
                else
                  if h : i < 114402 then
                    if h : i < 114250 then
                      checkRangeFast_sound clean01_vst_chk_943 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_944 (by omega) (by omega)
                  else
                    if h : i < 114571 then
                      checkRangeFast_sound clean01_vst_chk_945 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_946 (by omega) (by omega)
            else
              if h : i < 115911 then
                if h : i < 115271 then
                  if h : i < 115001 then
                    if h : i < 114864 then
                      checkRangeFast_sound clean01_vst_chk_947 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_948 (by omega) (by omega)
                  else
                    if h : i < 115140 then
                      checkRangeFast_sound clean01_vst_chk_949 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_950 (by omega) (by omega)
                else
                  if h : i < 115581 then
                    if h : i < 115400 then
                      checkRangeFast_sound clean01_vst_chk_951 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_952 (by omega) (by omega)
                  else
                    if h : i < 115784 then
                      checkRangeFast_sound clean01_vst_chk_953 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_954 (by omega) (by omega)
              else
                if h : i < 116524 then
                  if h : i < 116184 then
                    if h : i < 116048 then
                      checkRangeFast_sound clean01_vst_chk_955 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_956 (by omega) (by omega)
                  else
                    if h : i < 116307 then
                      checkRangeFast_sound clean01_vst_chk_957 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_958 (by omega) (by omega)
                else
                  if h : i < 116809 then
                    if h : i < 116664 then
                      checkRangeFast_sound clean01_vst_chk_959 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_960 (by omega) (by omega)
                  else
                    if h : i < 116946 then
                      checkRangeFast_sound clean01_vst_chk_961 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_962 (by omega) (by omega)
          else
            if h : i < 119741 then
              if h : i < 118387 then
                if h : i < 117836 then
                  if h : i < 117422 then
                    if h : i < 117246 then
                      checkRangeFast_sound clean01_vst_chk_963 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_964 (by omega) (by omega)
                  else
                    if h : i < 117662 then
                      checkRangeFast_sound clean01_vst_chk_965 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_966 (by omega) (by omega)
                else
                  if h : i < 118114 then
                    if h : i < 117970 then
                      checkRangeFast_sound clean01_vst_chk_967 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_968 (by omega) (by omega)
                  else
                    if h : i < 118224 then
                      checkRangeFast_sound clean01_vst_chk_969 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_970 (by omega) (by omega)
              else
                if h : i < 118930 then
                  if h : i < 118658 then
                    if h : i < 118533 then
                      checkRangeFast_sound clean01_vst_chk_971 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_972 (by omega) (by omega)
                  else
                    if h : i < 118807 then
                      checkRangeFast_sound clean01_vst_chk_973 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_974 (by omega) (by omega)
                else
                  if h : i < 119271 then
                    if h : i < 119084 then
                      checkRangeFast_sound clean01_vst_chk_975 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_976 (by omega) (by omega)
                  else
                    if h : i < 119562 then
                      checkRangeFast_sound clean01_vst_chk_977 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_978 (by omega) (by omega)
            else
              if h : i < 121108 then
                if h : i < 120463 then
                  if h : i < 120091 then
                    if h : i < 119933 then
                      checkRangeFast_sound clean01_vst_chk_979 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_980 (by omega) (by omega)
                  else
                    if h : i < 120302 then
                      checkRangeFast_sound clean01_vst_chk_981 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_982 (by omega) (by omega)
                else
                  if h : i < 120778 then
                    if h : i < 120614 then
                      checkRangeFast_sound clean01_vst_chk_983 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_984 (by omega) (by omega)
                  else
                    if h : i < 120952 then
                      checkRangeFast_sound clean01_vst_chk_985 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_986 (by omega) (by omega)
              else
                if h : i < 121796 then
                  if h : i < 121461 then
                    if h : i < 121264 then
                      checkRangeFast_sound clean01_vst_chk_987 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_988 (by omega) (by omega)
                  else
                    if h : i < 121635 then
                      checkRangeFast_sound clean01_vst_chk_989 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_990 (by omega) (by omega)
                else
                  if h : i < 122282 then
                    if h : i < 122036 then
                      checkRangeFast_sound clean01_vst_chk_991 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_992 (by omega) (by omega)
                  else
                    if h : i < 122479 then
                      checkRangeFast_sound clean01_vst_chk_993 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_vst_chk_994 (by omega) (by omega)

private theorem clean01_pe_all : ∀ i < 49732, (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) i = true := fun i hi =>
  if h : i < 24856 then
    if h : i < 13180 then
      if h : i < 6721 then
        if h : i < 3086 then
          if h : i < 1669 then
            if h : i < 936 then
              if h : i < 481 then
                if h : i < 242 then
                  if h : i < 135 then
                    checkRangeFast_sound clean01_pe_chk_0 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_1 (by omega) (by omega)
                else
                  if h : i < 358 then
                    checkRangeFast_sound clean01_pe_chk_2 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_3 (by omega) (by omega)
              else
                if h : i < 698 then
                  if h : i < 577 then
                    checkRangeFast_sound clean01_pe_chk_4 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_5 (by omega) (by omega)
                else
                  if h : i < 815 then
                    checkRangeFast_sound clean01_pe_chk_6 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_7 (by omega) (by omega)
            else
              if h : i < 1313 then
                if h : i < 1142 then
                  if h : i < 1023 then
                    checkRangeFast_sound clean01_pe_chk_8 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_9 (by omega) (by omega)
                else
                  if h : i < 1221 then
                    checkRangeFast_sound clean01_pe_chk_10 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_11 (by omega) (by omega)
              else
                if h : i < 1479 then
                  if h : i < 1392 then
                    checkRangeFast_sound clean01_pe_chk_12 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_13 (by omega) (by omega)
                else
                  if h : i < 1563 then
                    checkRangeFast_sound clean01_pe_chk_14 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_15 (by omega) (by omega)
          else
            if h : i < 2364 then
              if h : i < 2038 then
                if h : i < 1862 then
                  if h : i < 1770 then
                    checkRangeFast_sound clean01_pe_chk_16 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_17 (by omega) (by omega)
                else
                  if h : i < 1960 then
                    checkRangeFast_sound clean01_pe_chk_18 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_19 (by omega) (by omega)
              else
                if h : i < 2204 then
                  if h : i < 2130 then
                    checkRangeFast_sound clean01_pe_chk_20 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_21 (by omega) (by omega)
                else
                  if h : i < 2284 then
                    checkRangeFast_sound clean01_pe_chk_22 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_23 (by omega) (by omega)
            else
              if h : i < 2723 then
                if h : i < 2545 then
                  if h : i < 2458 then
                    checkRangeFast_sound clean01_pe_chk_24 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_25 (by omega) (by omega)
                else
                  if h : i < 2623 then
                    checkRangeFast_sound clean01_pe_chk_26 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_27 (by omega) (by omega)
              else
                if h : i < 2892 then
                  if h : i < 2796 then
                    checkRangeFast_sound clean01_pe_chk_28 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_29 (by omega) (by omega)
                else
                  if h : i < 2982 then
                    checkRangeFast_sound clean01_pe_chk_30 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_31 (by omega) (by omega)
        else
          if h : i < 4871 then
            if h : i < 4107 then
              if h : i < 3650 then
                if h : i < 3289 then
                  if h : i < 3183 then
                    checkRangeFast_sound clean01_pe_chk_32 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_33 (by omega) (by omega)
                else
                  if h : i < 3396 then
                    checkRangeFast_sound clean01_pe_chk_34 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_35 (by omega) (by omega)
              else
                if h : i < 3909 then
                  if h : i < 3797 then
                    checkRangeFast_sound clean01_pe_chk_36 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_37 (by omega) (by omega)
                else
                  if h : i < 4018 then
                    checkRangeFast_sound clean01_pe_chk_38 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_39 (by omega) (by omega)
            else
              if h : i < 4500 then
                if h : i < 4295 then
                  if h : i < 4220 then
                    checkRangeFast_sound clean01_pe_chk_40 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_41 (by omega) (by omega)
                else
                  if h : i < 4401 then
                    checkRangeFast_sound clean01_pe_chk_42 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_43 (by omega) (by omega)
              else
                if h : i < 4678 then
                  if h : i < 4588 then
                    checkRangeFast_sound clean01_pe_chk_44 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_45 (by omega) (by omega)
                else
                  if h : i < 4771 then
                    checkRangeFast_sound clean01_pe_chk_46 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_47 (by omega) (by omega)
          else
            if h : i < 5824 then
              if h : i < 5393 then
                if h : i < 5180 then
                  if h : i < 5014 then
                    checkRangeFast_sound clean01_pe_chk_48 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_49 (by omega) (by omega)
                else
                  if h : i < 5281 then
                    checkRangeFast_sound clean01_pe_chk_50 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_51 (by omega) (by omega)
              else
                if h : i < 5616 then
                  if h : i < 5500 then
                    checkRangeFast_sound clean01_pe_chk_52 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_53 (by omega) (by omega)
                else
                  if h : i < 5727 then
                    checkRangeFast_sound clean01_pe_chk_54 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_55 (by omega) (by omega)
            else
              if h : i < 6182 then
                if h : i < 6014 then
                  if h : i < 5924 then
                    checkRangeFast_sound clean01_pe_chk_56 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_57 (by omega) (by omega)
                else
                  if h : i < 6100 then
                    checkRangeFast_sound clean01_pe_chk_58 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_59 (by omega) (by omega)
              else
                if h : i < 6413 then
                  if h : i < 6293 then
                    checkRangeFast_sound clean01_pe_chk_60 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_61 (by omega) (by omega)
                else
                  if h : i < 6604 then
                    checkRangeFast_sound clean01_pe_chk_62 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_63 (by omega) (by omega)
      else
        if h : i < 9732 then
          if h : i < 8446 then
            if h : i < 7515 then
              if h : i < 7144 then
                if h : i < 6954 then
                  if h : i < 6841 then
                    checkRangeFast_sound clean01_pe_chk_64 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_65 (by omega) (by omega)
                else
                  if h : i < 7051 then
                    checkRangeFast_sound clean01_pe_chk_66 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_67 (by omega) (by omega)
              else
                if h : i < 7327 then
                  if h : i < 7235 then
                    checkRangeFast_sound clean01_pe_chk_68 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_69 (by omega) (by omega)
                else
                  if h : i < 7420 then
                    checkRangeFast_sound clean01_pe_chk_70 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_71 (by omega) (by omega)
            else
              if h : i < 8077 then
                if h : i < 7815 then
                  if h : i < 7644 then
                    checkRangeFast_sound clean01_pe_chk_72 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_73 (by omega) (by omega)
                else
                  if h : i < 7978 then
                    checkRangeFast_sound clean01_pe_chk_74 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_75 (by omega) (by omega)
              else
                if h : i < 8258 then
                  if h : i < 8173 then
                    checkRangeFast_sound clean01_pe_chk_76 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_77 (by omega) (by omega)
                else
                  if h : i < 8351 then
                    checkRangeFast_sound clean01_pe_chk_78 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_79 (by omega) (by omega)
          else
            if h : i < 9141 then
              if h : i < 8748 then
                if h : i < 8603 then
                  if h : i < 8518 then
                    checkRangeFast_sound clean01_pe_chk_80 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_81 (by omega) (by omega)
                else
                  if h : i < 8661 then
                    checkRangeFast_sound clean01_pe_chk_82 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_83 (by omega) (by omega)
              else
                if h : i < 8910 then
                  if h : i < 8803 then
                    checkRangeFast_sound clean01_pe_chk_84 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_85 (by omega) (by omega)
                else
                  if h : i < 9039 then
                    checkRangeFast_sound clean01_pe_chk_86 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_87 (by omega) (by omega)
            else
              if h : i < 9495 then
                if h : i < 9343 then
                  if h : i < 9252 then
                    checkRangeFast_sound clean01_pe_chk_88 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_89 (by omega) (by omega)
                else
                  if h : i < 9422 then
                    checkRangeFast_sound clean01_pe_chk_90 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_91 (by omega) (by omega)
              else
                if h : i < 9616 then
                  if h : i < 9557 then
                    checkRangeFast_sound clean01_pe_chk_92 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_93 (by omega) (by omega)
                else
                  if h : i < 9680 then
                    checkRangeFast_sound clean01_pe_chk_94 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_95 (by omega) (by omega)
        else
          if h : i < 11443 then
            if h : i < 10522 then
              if h : i < 10016 then
                if h : i < 9862 then
                  if h : i < 9794 then
                    checkRangeFast_sound clean01_pe_chk_96 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_97 (by omega) (by omega)
                else
                  if h : i < 9933 then
                    checkRangeFast_sound clean01_pe_chk_98 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_99 (by omega) (by omega)
              else
                if h : i < 10218 then
                  if h : i < 10095 then
                    checkRangeFast_sound clean01_pe_chk_100 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_101 (by omega) (by omega)
                else
                  if h : i < 10386 then
                    checkRangeFast_sound clean01_pe_chk_102 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_103 (by omega) (by omega)
            else
              if h : i < 10959 then
                if h : i < 10752 then
                  if h : i < 10639 then
                    checkRangeFast_sound clean01_pe_chk_104 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_105 (by omega) (by omega)
                else
                  if h : i < 10859 then
                    checkRangeFast_sound clean01_pe_chk_106 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_107 (by omega) (by omega)
              else
                if h : i < 11194 then
                  if h : i < 11054 then
                    checkRangeFast_sound clean01_pe_chk_108 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_109 (by omega) (by omega)
                else
                  if h : i < 11334 then
                    checkRangeFast_sound clean01_pe_chk_110 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_111 (by omega) (by omega)
          else
            if h : i < 12317 then
              if h : i < 11835 then
                if h : i < 11596 then
                  if h : i < 11528 then
                    checkRangeFast_sound clean01_pe_chk_112 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_113 (by omega) (by omega)
                else
                  if h : i < 11688 then
                    checkRangeFast_sound clean01_pe_chk_114 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_115 (by omega) (by omega)
              else
                if h : i < 12140 then
                  if h : i < 12027 then
                    checkRangeFast_sound clean01_pe_chk_116 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_117 (by omega) (by omega)
                else
                  if h : i < 12233 then
                    checkRangeFast_sound clean01_pe_chk_118 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_119 (by omega) (by omega)
            else
              if h : i < 12808 then
                if h : i < 12546 then
                  if h : i < 12389 then
                    checkRangeFast_sound clean01_pe_chk_120 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_121 (by omega) (by omega)
                else
                  if h : i < 12676 then
                    checkRangeFast_sound clean01_pe_chk_122 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_123 (by omega) (by omega)
              else
                if h : i < 13005 then
                  if h : i < 12920 then
                    checkRangeFast_sound clean01_pe_chk_124 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_125 (by omega) (by omega)
                else
                  if h : i < 13107 then
                    checkRangeFast_sound clean01_pe_chk_126 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_127 (by omega) (by omega)
    else
      if h : i < 19024 then
        if h : i < 16806 then
          if h : i < 15143 then
            if h : i < 14479 then
              if h : i < 13845 then
                if h : i < 13459 then
                  if h : i < 13292 then
                    checkRangeFast_sound clean01_pe_chk_128 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_129 (by omega) (by omega)
                else
                  if h : i < 13701 then
                    checkRangeFast_sound clean01_pe_chk_130 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_131 (by omega) (by omega)
              else
                if h : i < 14119 then
                  if h : i < 13989 then
                    checkRangeFast_sound clean01_pe_chk_132 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_133 (by omega) (by omega)
                else
                  if h : i < 14280 then
                    checkRangeFast_sound clean01_pe_chk_134 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_135 (by omega) (by omega)
            else
              if h : i < 14869 then
                if h : i < 14685 then
                  if h : i < 14590 then
                    checkRangeFast_sound clean01_pe_chk_136 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_137 (by omega) (by omega)
                else
                  if h : i < 14774 then
                    checkRangeFast_sound clean01_pe_chk_138 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_139 (by omega) (by omega)
              else
                if h : i < 14998 then
                  if h : i < 14933 then
                    checkRangeFast_sound clean01_pe_chk_140 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_141 (by omega) (by omega)
                else
                  if h : i < 15074 then
                    checkRangeFast_sound clean01_pe_chk_142 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_143 (by omega) (by omega)
          else
            if h : i < 16045 then
              if h : i < 15634 then
                if h : i < 15321 then
                  if h : i < 15208 then
                    checkRangeFast_sound clean01_pe_chk_144 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_145 (by omega) (by omega)
                else
                  if h : i < 15485 then
                    checkRangeFast_sound clean01_pe_chk_146 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_147 (by omega) (by omega)
              else
                if h : i < 15858 then
                  if h : i < 15757 then
                    checkRangeFast_sound clean01_pe_chk_148 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_149 (by omega) (by omega)
                else
                  if h : i < 15954 then
                    checkRangeFast_sound clean01_pe_chk_150 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_151 (by omega) (by omega)
            else
              if h : i < 16369 then
                if h : i < 16201 then
                  if h : i < 16122 then
                    checkRangeFast_sound clean01_pe_chk_152 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_153 (by omega) (by omega)
                else
                  if h : i < 16281 then
                    checkRangeFast_sound clean01_pe_chk_154 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_155 (by omega) (by omega)
              else
                if h : i < 16616 then
                  if h : i < 16483 then
                    checkRangeFast_sound clean01_pe_chk_156 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_157 (by omega) (by omega)
                else
                  if h : i < 16722 then
                    checkRangeFast_sound clean01_pe_chk_158 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_159 (by omega) (by omega)
        else
          if h : i < 17920 then
            if h : i < 17437 then
              if h : i < 17068 then
                if h : i < 16948 then
                  if h : i < 16881 then
                    checkRangeFast_sound clean01_pe_chk_160 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_161 (by omega) (by omega)
                else
                  if h : i < 17011 then
                    checkRangeFast_sound clean01_pe_chk_162 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_163 (by omega) (by omega)
              else
                if h : i < 17278 then
                  if h : i < 17200 then
                    checkRangeFast_sound clean01_pe_chk_164 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_165 (by omega) (by omega)
                else
                  if h : i < 17374 then
                    checkRangeFast_sound clean01_pe_chk_166 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_167 (by omega) (by omega)
            else
              if h : i < 17701 then
                if h : i < 17580 then
                  if h : i < 17512 then
                    checkRangeFast_sound clean01_pe_chk_168 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_169 (by omega) (by omega)
                else
                  if h : i < 17642 then
                    checkRangeFast_sound clean01_pe_chk_170 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_171 (by omega) (by omega)
              else
                if h : i < 17815 then
                  if h : i < 17763 then
                    checkRangeFast_sound clean01_pe_chk_172 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_173 (by omega) (by omega)
                else
                  if h : i < 17870 then
                    checkRangeFast_sound clean01_pe_chk_174 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_175 (by omega) (by omega)
          else
            if h : i < 18565 then
              if h : i < 18228 then
                if h : i < 18051 then
                  if h : i < 17990 then
                    checkRangeFast_sound clean01_pe_chk_176 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_177 (by omega) (by omega)
                else
                  if h : i < 18119 then
                    checkRangeFast_sound clean01_pe_chk_178 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_179 (by omega) (by omega)
              else
                if h : i < 18411 then
                  if h : i < 18333 then
                    checkRangeFast_sound clean01_pe_chk_180 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_181 (by omega) (by omega)
                else
                  if h : i < 18487 then
                    checkRangeFast_sound clean01_pe_chk_182 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_183 (by omega) (by omega)
            else
              if h : i < 18804 then
                if h : i < 18699 then
                  if h : i < 18633 then
                    checkRangeFast_sound clean01_pe_chk_184 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_185 (by omega) (by omega)
                else
                  if h : i < 18754 then
                    checkRangeFast_sound clean01_pe_chk_186 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_187 (by omega) (by omega)
              else
                if h : i < 18913 then
                  if h : i < 18860 then
                    checkRangeFast_sound clean01_pe_chk_188 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_189 (by omega) (by omega)
                else
                  if h : i < 18968 then
                    checkRangeFast_sound clean01_pe_chk_190 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_191 (by omega) (by omega)
      else
        if h : i < 21813 then
          if h : i < 20227 then
            if h : i < 19677 then
              if h : i < 19295 then
                if h : i < 19140 then
                  if h : i < 19085 then
                    checkRangeFast_sound clean01_pe_chk_192 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_193 (by omega) (by omega)
                else
                  if h : i < 19207 then
                    checkRangeFast_sound clean01_pe_chk_194 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_195 (by omega) (by omega)
              else
                if h : i < 19506 then
                  if h : i < 19374 then
                    checkRangeFast_sound clean01_pe_chk_196 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_197 (by omega) (by omega)
                else
                  if h : i < 19594 then
                    checkRangeFast_sound clean01_pe_chk_198 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_199 (by omega) (by omega)
            else
              if h : i < 19957 then
                if h : i < 19835 then
                  if h : i < 19769 then
                    checkRangeFast_sound clean01_pe_chk_200 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_201 (by omega) (by omega)
                else
                  if h : i < 19896 then
                    checkRangeFast_sound clean01_pe_chk_202 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_203 (by omega) (by omega)
              else
                if h : i < 20077 then
                  if h : i < 20018 then
                    checkRangeFast_sound clean01_pe_chk_204 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_205 (by omega) (by omega)
                else
                  if h : i < 20150 then
                    checkRangeFast_sound clean01_pe_chk_206 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_207 (by omega) (by omega)
          else
            if h : i < 21125 then
              if h : i < 20625 then
                if h : i < 20359 then
                  if h : i < 20285 then
                    checkRangeFast_sound clean01_pe_chk_208 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_209 (by omega) (by omega)
                else
                  if h : i < 20469 then
                    checkRangeFast_sound clean01_pe_chk_210 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_211 (by omega) (by omega)
              else
                if h : i < 20912 then
                  if h : i < 20766 then
                    checkRangeFast_sound clean01_pe_chk_212 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_213 (by omega) (by omega)
                else
                  if h : i < 21025 then
                    checkRangeFast_sound clean01_pe_chk_214 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_215 (by omega) (by omega)
            else
              if h : i < 21580 then
                if h : i < 21331 then
                  if h : i < 21226 then
                    checkRangeFast_sound clean01_pe_chk_216 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_217 (by omega) (by omega)
                else
                  if h : i < 21452 then
                    checkRangeFast_sound clean01_pe_chk_218 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_219 (by omega) (by omega)
              else
                if h : i < 21687 then
                  if h : i < 21636 then
                    checkRangeFast_sound clean01_pe_chk_220 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_221 (by omega) (by omega)
                else
                  if h : i < 21750 then
                    checkRangeFast_sound clean01_pe_chk_222 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_223 (by omega) (by omega)
        else
          if h : i < 23148 then
            if h : i < 22240 then
              if h : i < 22035 then
                if h : i < 21924 then
                  if h : i < 21868 then
                    checkRangeFast_sound clean01_pe_chk_224 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_225 (by omega) (by omega)
                else
                  if h : i < 21982 then
                    checkRangeFast_sound clean01_pe_chk_226 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_227 (by omega) (by omega)
              else
                if h : i < 22136 then
                  if h : i < 22098 then
                    checkRangeFast_sound clean01_pe_chk_228 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_229 (by omega) (by omega)
                else
                  if h : i < 22196 then
                    checkRangeFast_sound clean01_pe_chk_230 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_231 (by omega) (by omega)
            else
              if h : i < 22617 then
                if h : i < 22343 then
                  if h : i < 22286 then
                    checkRangeFast_sound clean01_pe_chk_232 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_233 (by omega) (by omega)
                else
                  if h : i < 22436 then
                    checkRangeFast_sound clean01_pe_chk_234 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_235 (by omega) (by omega)
              else
                if h : i < 22885 then
                  if h : i < 22764 then
                    checkRangeFast_sound clean01_pe_chk_236 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_237 (by omega) (by omega)
                else
                  if h : i < 22985 then
                    checkRangeFast_sound clean01_pe_chk_238 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_239 (by omega) (by omega)
          else
            if h : i < 23939 then
              if h : i < 23544 then
                if h : i < 23385 then
                  if h : i < 23281 then
                    checkRangeFast_sound clean01_pe_chk_240 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_241 (by omega) (by omega)
                else
                  if h : i < 23473 then
                    checkRangeFast_sound clean01_pe_chk_242 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_243 (by omega) (by omega)
              else
                if h : i < 23672 then
                  if h : i < 23612 then
                    checkRangeFast_sound clean01_pe_chk_244 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_245 (by omega) (by omega)
                else
                  if h : i < 23788 then
                    checkRangeFast_sound clean01_pe_chk_246 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_247 (by omega) (by omega)
            else
              if h : i < 24357 then
                if h : i < 24168 then
                  if h : i < 24066 then
                    checkRangeFast_sound clean01_pe_chk_248 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_249 (by omega) (by omega)
                else
                  if h : i < 24256 then
                    checkRangeFast_sound clean01_pe_chk_250 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_251 (by omega) (by omega)
              else
                if h : i < 24657 then
                  if h : i < 24501 then
                    checkRangeFast_sound clean01_pe_chk_252 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_253 (by omega) (by omega)
                else
                  if h : i < 24772 then
                    checkRangeFast_sound clean01_pe_chk_254 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_255 (by omega) (by omega)
  else
    if h : i < 36008 then
      if h : i < 30444 then
        if h : i < 27656 then
          if h : i < 26243 then
            if h : i < 25608 then
              if h : i < 25295 then
                if h : i < 25097 then
                  if h : i < 24966 then
                    checkRangeFast_sound clean01_pe_chk_256 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_257 (by omega) (by omega)
                else
                  if h : i < 25207 then
                    checkRangeFast_sound clean01_pe_chk_258 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_259 (by omega) (by omega)
              else
                if h : i < 25456 then
                  if h : i < 25377 then
                    checkRangeFast_sound clean01_pe_chk_260 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_261 (by omega) (by omega)
                else
                  if h : i < 25535 then
                    checkRangeFast_sound clean01_pe_chk_262 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_263 (by omega) (by omega)
            else
              if h : i < 25995 then
                if h : i < 25818 then
                  if h : i < 25705 then
                    checkRangeFast_sound clean01_pe_chk_264 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_265 (by omega) (by omega)
                else
                  if h : i < 25914 then
                    checkRangeFast_sound clean01_pe_chk_266 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_267 (by omega) (by omega)
              else
                if h : i < 26131 then
                  if h : i < 26066 then
                    checkRangeFast_sound clean01_pe_chk_268 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_269 (by omega) (by omega)
                else
                  if h : i < 26180 then
                    checkRangeFast_sound clean01_pe_chk_270 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_271 (by omega) (by omega)
          else
            if h : i < 26978 then
              if h : i < 26516 then
                if h : i < 26339 then
                  if h : i < 26293 then
                    checkRangeFast_sound clean01_pe_chk_272 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_273 (by omega) (by omega)
                else
                  if h : i < 26398 then
                    checkRangeFast_sound clean01_pe_chk_274 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_275 (by omega) (by omega)
              else
                if h : i < 26792 then
                  if h : i < 26672 then
                    checkRangeFast_sound clean01_pe_chk_276 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_277 (by omega) (by omega)
                else
                  if h : i < 26889 then
                    checkRangeFast_sound clean01_pe_chk_278 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_279 (by omega) (by omega)
            else
              if h : i < 27310 then
                if h : i < 27151 then
                  if h : i < 27064 then
                    checkRangeFast_sound clean01_pe_chk_280 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_281 (by omega) (by omega)
                else
                  if h : i < 27229 then
                    checkRangeFast_sound clean01_pe_chk_282 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_283 (by omega) (by omega)
              else
                if h : i < 27512 then
                  if h : i < 27423 then
                    checkRangeFast_sound clean01_pe_chk_284 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_285 (by omega) (by omega)
                else
                  if h : i < 27589 then
                    checkRangeFast_sound clean01_pe_chk_286 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_287 (by omega) (by omega)
        else
          if h : i < 29218 then
            if h : i < 28462 then
              if h : i < 27993 then
                if h : i < 27784 then
                  if h : i < 27729 then
                    checkRangeFast_sound clean01_pe_chk_288 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_289 (by omega) (by omega)
                else
                  if h : i < 27863 then
                    checkRangeFast_sound clean01_pe_chk_290 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_291 (by omega) (by omega)
              else
                if h : i < 28177 then
                  if h : i < 28098 then
                    checkRangeFast_sound clean01_pe_chk_292 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_293 (by omega) (by omega)
                else
                  if h : i < 28293 then
                    checkRangeFast_sound clean01_pe_chk_294 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_295 (by omega) (by omega)
            else
              if h : i < 28873 then
                if h : i < 28653 then
                  if h : i < 28571 then
                    checkRangeFast_sound clean01_pe_chk_296 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_297 (by omega) (by omega)
                else
                  if h : i < 28747 then
                    checkRangeFast_sound clean01_pe_chk_298 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_299 (by omega) (by omega)
              else
                if h : i < 29077 then
                  if h : i < 28981 then
                    checkRangeFast_sound clean01_pe_chk_300 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_301 (by omega) (by omega)
                else
                  if h : i < 29151 then
                    checkRangeFast_sound clean01_pe_chk_302 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_303 (by omega) (by omega)
          else
            if h : i < 29887 then
              if h : i < 29528 then
                if h : i < 29348 then
                  if h : i < 29295 then
                    checkRangeFast_sound clean01_pe_chk_304 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_305 (by omega) (by omega)
                else
                  if h : i < 29420 then
                    checkRangeFast_sound clean01_pe_chk_306 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_307 (by omega) (by omega)
              else
                if h : i < 29740 then
                  if h : i < 29634 then
                    checkRangeFast_sound clean01_pe_chk_308 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_309 (by omega) (by omega)
                else
                  if h : i < 29825 then
                    checkRangeFast_sound clean01_pe_chk_310 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_311 (by omega) (by omega)
            else
              if h : i < 30184 then
                if h : i < 30008 then
                  if h : i < 29937 then
                    checkRangeFast_sound clean01_pe_chk_312 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_313 (by omega) (by omega)
                else
                  if h : i < 30101 then
                    checkRangeFast_sound clean01_pe_chk_314 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_315 (by omega) (by omega)
              else
                if h : i < 30319 then
                  if h : i < 30255 then
                    checkRangeFast_sound clean01_pe_chk_316 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_317 (by omega) (by omega)
                else
                  if h : i < 30373 then
                    checkRangeFast_sound clean01_pe_chk_318 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_319 (by omega) (by omega)
      else
        if h : i < 33152 then
          if h : i < 31678 then
            if h : i < 30998 then
              if h : i < 30719 then
                if h : i < 30585 then
                  if h : i < 30502 then
                    checkRangeFast_sound clean01_pe_chk_320 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_321 (by omega) (by omega)
                else
                  if h : i < 30633 then
                    checkRangeFast_sound clean01_pe_chk_322 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_323 (by omega) (by omega)
              else
                if h : i < 30877 then
                  if h : i < 30798 then
                    checkRangeFast_sound clean01_pe_chk_324 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_325 (by omega) (by omega)
                else
                  if h : i < 30943 then
                    checkRangeFast_sound clean01_pe_chk_326 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_327 (by omega) (by omega)
            else
              if h : i < 31334 then
                if h : i < 31129 then
                  if h : i < 31067 then
                    checkRangeFast_sound clean01_pe_chk_328 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_329 (by omega) (by omega)
                else
                  if h : i < 31253 then
                    checkRangeFast_sound clean01_pe_chk_330 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_331 (by omega) (by omega)
              else
                if h : i < 31469 then
                  if h : i < 31409 then
                    checkRangeFast_sound clean01_pe_chk_332 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_333 (by omega) (by omega)
                else
                  if h : i < 31547 then
                    checkRangeFast_sound clean01_pe_chk_334 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_335 (by omega) (by omega)
          else
            if h : i < 32421 then
              if h : i < 31999 then
                if h : i < 31852 then
                  if h : i < 31776 then
                    checkRangeFast_sound clean01_pe_chk_336 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_337 (by omega) (by omega)
                else
                  if h : i < 31924 then
                    checkRangeFast_sound clean01_pe_chk_338 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_339 (by omega) (by omega)
              else
                if h : i < 32230 then
                  if h : i < 32095 then
                    checkRangeFast_sound clean01_pe_chk_340 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_341 (by omega) (by omega)
                else
                  if h : i < 32331 then
                    checkRangeFast_sound clean01_pe_chk_342 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_343 (by omega) (by omega)
            else
              if h : i < 32819 then
                if h : i < 32574 then
                  if h : i < 32502 then
                    checkRangeFast_sound clean01_pe_chk_344 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_345 (by omega) (by omega)
                else
                  if h : i < 32704 then
                    checkRangeFast_sound clean01_pe_chk_346 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_347 (by omega) (by omega)
              else
                if h : i < 32961 then
                  if h : i < 32895 then
                    checkRangeFast_sound clean01_pe_chk_348 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_349 (by omega) (by omega)
                else
                  if h : i < 33061 then
                    checkRangeFast_sound clean01_pe_chk_350 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_351 (by omega) (by omega)
        else
          if h : i < 34599 then
            if h : i < 33895 then
              if h : i < 33483 then
                if h : i < 33324 then
                  if h : i < 33250 then
                    checkRangeFast_sound clean01_pe_chk_352 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_353 (by omega) (by omega)
                else
                  if h : i < 33397 then
                    checkRangeFast_sound clean01_pe_chk_354 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_355 (by omega) (by omega)
              else
                if h : i < 33689 then
                  if h : i < 33576 then
                    checkRangeFast_sound clean01_pe_chk_356 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_357 (by omega) (by omega)
                else
                  if h : i < 33801 then
                    checkRangeFast_sound clean01_pe_chk_358 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_359 (by omega) (by omega)
            else
              if h : i < 34236 then
                if h : i < 34047 then
                  if h : i < 33977 then
                    checkRangeFast_sound clean01_pe_chk_360 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_361 (by omega) (by omega)
                else
                  if h : i < 34144 then
                    checkRangeFast_sound clean01_pe_chk_362 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_363 (by omega) (by omega)
              else
                if h : i < 34409 then
                  if h : i < 34325 then
                    checkRangeFast_sound clean01_pe_chk_364 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_365 (by omega) (by omega)
                else
                  if h : i < 34498 then
                    checkRangeFast_sound clean01_pe_chk_366 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_367 (by omega) (by omega)
          else
            if h : i < 35371 then
              if h : i < 34996 then
                if h : i < 34813 then
                  if h : i < 34716 then
                    checkRangeFast_sound clean01_pe_chk_368 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_369 (by omega) (by omega)
                else
                  if h : i < 34900 then
                    checkRangeFast_sound clean01_pe_chk_370 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_371 (by omega) (by omega)
              else
                if h : i < 35204 then
                  if h : i < 35092 then
                    checkRangeFast_sound clean01_pe_chk_372 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_373 (by omega) (by omega)
                else
                  if h : i < 35297 then
                    checkRangeFast_sound clean01_pe_chk_374 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_375 (by omega) (by omega)
            else
              if h : i < 35728 then
                if h : i < 35527 then
                  if h : i < 35442 then
                    checkRangeFast_sound clean01_pe_chk_376 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_377 (by omega) (by omega)
                else
                  if h : i < 35635 then
                    checkRangeFast_sound clean01_pe_chk_378 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_379 (by omega) (by omega)
              else
                if h : i < 35869 then
                  if h : i < 35804 then
                    checkRangeFast_sound clean01_pe_chk_380 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_381 (by omega) (by omega)
                else
                  if h : i < 35934 then
                    checkRangeFast_sound clean01_pe_chk_382 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_383 (by omega) (by omega)
    else
      if h : i < 42365 then
        if h : i < 39162 then
          if h : i < 37396 then
            if h : i < 36717 then
              if h : i < 36418 then
                if h : i < 36246 then
                  if h : i < 36094 then
                    checkRangeFast_sound clean01_pe_chk_384 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_385 (by omega) (by omega)
                else
                  if h : i < 36348 then
                    checkRangeFast_sound clean01_pe_chk_386 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_387 (by omega) (by omega)
              else
                if h : i < 36555 then
                  if h : i < 36487 then
                    checkRangeFast_sound clean01_pe_chk_388 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_389 (by omega) (by omega)
                else
                  if h : i < 36646 then
                    checkRangeFast_sound clean01_pe_chk_390 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_391 (by omega) (by omega)
            else
              if h : i < 36960 then
                if h : i < 36854 then
                  if h : i < 36787 then
                    checkRangeFast_sound clean01_pe_chk_392 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_393 (by omega) (by omega)
                else
                  if h : i < 36904 then
                    checkRangeFast_sound clean01_pe_chk_394 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_395 (by omega) (by omega)
              else
                if h : i < 37089 then
                  if h : i < 37014 then
                    checkRangeFast_sound clean01_pe_chk_396 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_397 (by omega) (by omega)
                else
                  if h : i < 37246 then
                    checkRangeFast_sound clean01_pe_chk_398 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_399 (by omega) (by omega)
          else
            if h : i < 38307 then
              if h : i < 37996 then
                if h : i < 37705 then
                  if h : i < 37558 then
                    checkRangeFast_sound clean01_pe_chk_400 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_401 (by omega) (by omega)
                else
                  if h : i < 37912 then
                    checkRangeFast_sound clean01_pe_chk_402 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_403 (by omega) (by omega)
              else
                if h : i < 38165 then
                  if h : i < 38089 then
                    checkRangeFast_sound clean01_pe_chk_404 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_405 (by omega) (by omega)
                else
                  if h : i < 38236 then
                    checkRangeFast_sound clean01_pe_chk_406 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_407 (by omega) (by omega)
            else
              if h : i < 38745 then
                if h : i < 38511 then
                  if h : i < 38390 then
                    checkRangeFast_sound clean01_pe_chk_408 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_409 (by omega) (by omega)
                else
                  if h : i < 38630 then
                    checkRangeFast_sound clean01_pe_chk_410 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_411 (by omega) (by omega)
              else
                if h : i < 38920 then
                  if h : i < 38836 then
                    checkRangeFast_sound clean01_pe_chk_412 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_413 (by omega) (by omega)
                else
                  if h : i < 39025 then
                    checkRangeFast_sound clean01_pe_chk_414 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_415 (by omega) (by omega)
        else
          if h : i < 40733 then
            if h : i < 39931 then
              if h : i < 39517 then
                if h : i < 39349 then
                  if h : i < 39257 then
                    checkRangeFast_sound clean01_pe_chk_416 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_417 (by omega) (by omega)
                else
                  if h : i < 39437 then
                    checkRangeFast_sound clean01_pe_chk_418 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_419 (by omega) (by omega)
              else
                if h : i < 39769 then
                  if h : i < 39616 then
                    checkRangeFast_sound clean01_pe_chk_420 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_421 (by omega) (by omega)
                else
                  if h : i < 39852 then
                    checkRangeFast_sound clean01_pe_chk_422 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_423 (by omega) (by omega)
            else
              if h : i < 40259 then
                if h : i < 40076 then
                  if h : i < 40008 then
                    checkRangeFast_sound clean01_pe_chk_424 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_425 (by omega) (by omega)
                else
                  if h : i < 40150 then
                    checkRangeFast_sound clean01_pe_chk_426 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_427 (by omega) (by omega)
              else
                if h : i < 40471 then
                  if h : i < 40363 then
                    checkRangeFast_sound clean01_pe_chk_428 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_429 (by omega) (by omega)
                else
                  if h : i < 40563 then
                    checkRangeFast_sound clean01_pe_chk_430 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_431 (by omega) (by omega)
          else
            if h : i < 41627 then
              if h : i < 41188 then
                if h : i < 40945 then
                  if h : i < 40851 then
                    checkRangeFast_sound clean01_pe_chk_432 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_433 (by omega) (by omega)
                else
                  if h : i < 41041 then
                    checkRangeFast_sound clean01_pe_chk_434 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_435 (by omega) (by omega)
              else
                if h : i < 41420 then
                  if h : i < 41315 then
                    checkRangeFast_sound clean01_pe_chk_436 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_437 (by omega) (by omega)
                else
                  if h : i < 41523 then
                    checkRangeFast_sound clean01_pe_chk_438 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_439 (by omega) (by omega)
            else
              if h : i < 42013 then
                if h : i < 41807 then
                  if h : i < 41716 then
                    checkRangeFast_sound clean01_pe_chk_440 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_441 (by omega) (by omega)
                else
                  if h : i < 41907 then
                    checkRangeFast_sound clean01_pe_chk_442 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_443 (by omega) (by omega)
              else
                if h : i < 42221 then
                  if h : i < 42135 then
                    checkRangeFast_sound clean01_pe_chk_444 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_445 (by omega) (by omega)
                else
                  if h : i < 42289 then
                    checkRangeFast_sound clean01_pe_chk_446 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_447 (by omega) (by omega)
      else
        if h : i < 45227 then
          if h : i < 43853 then
            if h : i < 43119 then
              if h : i < 42742 then
                if h : i < 42505 then
                  if h : i < 42435 then
                    checkRangeFast_sound clean01_pe_chk_448 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_449 (by omega) (by omega)
                else
                  if h : i < 42617 then
                    checkRangeFast_sound clean01_pe_chk_450 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_451 (by omega) (by omega)
              else
                if h : i < 42927 then
                  if h : i < 42840 then
                    checkRangeFast_sound clean01_pe_chk_452 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_453 (by omega) (by omega)
                else
                  if h : i < 43007 then
                    checkRangeFast_sound clean01_pe_chk_454 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_455 (by omega) (by omega)
            else
              if h : i < 43489 then
                if h : i < 43308 then
                  if h : i < 43208 then
                    checkRangeFast_sound clean01_pe_chk_456 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_457 (by omega) (by omega)
                else
                  if h : i < 43404 then
                    checkRangeFast_sound clean01_pe_chk_458 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_459 (by omega) (by omega)
              else
                if h : i < 43624 then
                  if h : i < 43556 then
                    checkRangeFast_sound clean01_pe_chk_460 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_461 (by omega) (by omega)
                else
                  if h : i < 43699 then
                    checkRangeFast_sound clean01_pe_chk_462 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_463 (by omega) (by omega)
          else
            if h : i < 44579 then
              if h : i < 44207 then
                if h : i < 44014 then
                  if h : i < 43944 then
                    checkRangeFast_sound clean01_pe_chk_464 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_465 (by omega) (by omega)
                else
                  if h : i < 44133 then
                    checkRangeFast_sound clean01_pe_chk_466 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_467 (by omega) (by omega)
              else
                if h : i < 44380 then
                  if h : i < 44314 then
                    checkRangeFast_sound clean01_pe_chk_468 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_469 (by omega) (by omega)
                else
                  if h : i < 44446 then
                    checkRangeFast_sound clean01_pe_chk_470 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_471 (by omega) (by omega)
            else
              if h : i < 44897 then
                if h : i < 44764 then
                  if h : i < 44658 then
                    checkRangeFast_sound clean01_pe_chk_472 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_473 (by omega) (by omega)
                else
                  if h : i < 44828 then
                    checkRangeFast_sound clean01_pe_chk_474 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_475 (by omega) (by omega)
              else
                if h : i < 45068 then
                  if h : i < 44994 then
                    checkRangeFast_sound clean01_pe_chk_476 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_477 (by omega) (by omega)
                else
                  if h : i < 45157 then
                    checkRangeFast_sound clean01_pe_chk_478 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_479 (by omega) (by omega)
        else
          if h : i < 47113 then
            if h : i < 46121 then
              if h : i < 45618 then
                if h : i < 45395 then
                  if h : i < 45319 then
                    checkRangeFast_sound clean01_pe_chk_480 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_481 (by omega) (by omega)
                else
                  if h : i < 45506 then
                    checkRangeFast_sound clean01_pe_chk_482 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_483 (by omega) (by omega)
              else
                if h : i < 45853 then
                  if h : i < 45736 then
                    checkRangeFast_sound clean01_pe_chk_484 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_485 (by omega) (by omega)
                else
                  if h : i < 46020 then
                    checkRangeFast_sound clean01_pe_chk_486 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_487 (by omega) (by omega)
            else
              if h : i < 46533 then
                if h : i < 46363 then
                  if h : i < 46222 then
                    checkRangeFast_sound clean01_pe_chk_488 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_489 (by omega) (by omega)
                else
                  if h : i < 46446 then
                    checkRangeFast_sound clean01_pe_chk_490 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_491 (by omega) (by omega)
              else
                if h : i < 46724 then
                  if h : i < 46635 then
                    checkRangeFast_sound clean01_pe_chk_492 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_493 (by omega) (by omega)
                else
                  if h : i < 46879 then
                    checkRangeFast_sound clean01_pe_chk_494 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_495 (by omega) (by omega)
          else
            if h : i < 47859 then
              if h : i < 47427 then
                if h : i < 47261 then
                  if h : i < 47181 then
                    checkRangeFast_sound clean01_pe_chk_496 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_497 (by omega) (by omega)
                else
                  if h : i < 47345 then
                    checkRangeFast_sound clean01_pe_chk_498 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_499 (by omega) (by omega)
              else
                if h : i < 47677 then
                  if h : i < 47501 then
                    checkRangeFast_sound clean01_pe_chk_500 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_501 (by omega) (by omega)
                else
                  if h : i < 47764 then
                    checkRangeFast_sound clean01_pe_chk_502 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_503 (by omega) (by omega)
            else
              if h : i < 48569 then
                if h : i < 48189 then
                  if h : i < 47994 then
                    checkRangeFast_sound clean01_pe_chk_504 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_505 (by omega) (by omega)
                else
                  if h : i < 48408 then
                    checkRangeFast_sound clean01_pe_chk_506 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_507 (by omega) (by omega)
              else
                if h : i < 48932 then
                  if h : i < 48771 then
                    checkRangeFast_sound clean01_pe_chk_508 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_pe_chk_509 (by omega) (by omega)
                else
                  if h : i < 49155 then
                    checkRangeFast_sound clean01_pe_chk_510 (by omega) (by omega)
                  else
                    if h : i < 49402 then
                      checkRangeFast_sound clean01_pe_chk_511 (by omega) (by omega)
                    else
                      checkRangeFast_sound clean01_pe_chk_512 (by omega) (by omega)

private theorem clean01_node_all : ∀ i < 620890, (clean01_checkNodeAll) i = true := fun i hi =>
  if h : i < 197682 then
    if h : i < 86589 then
      if h : i < 34676 then
        if h : i < 13476 then
          if h : i < 5340 then
            if h : i < 2610 then
              if h : i < 1304 then
                if h : i < 432 then
                  checkRangeFast_sound clean01_node_chk_0 (by omega) (by omega)
                else
                  if h : i < 866 then
                    checkRangeFast_sound clean01_node_chk_1 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_2 (by omega) (by omega)
              else
                if h : i < 1741 then
                  checkRangeFast_sound clean01_node_chk_3 (by omega) (by omega)
                else
                  if h : i < 2178 then
                    checkRangeFast_sound clean01_node_chk_4 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_5 (by omega) (by omega)
            else
              if h : i < 3921 then
                if h : i < 3047 then
                  checkRangeFast_sound clean01_node_chk_6 (by omega) (by omega)
                else
                  if h : i < 3482 then
                    checkRangeFast_sound clean01_node_chk_7 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_8 (by omega) (by omega)
              else
                if h : i < 4460 then
                  checkRangeFast_sound clean01_node_chk_9 (by omega) (by omega)
                else
                  if h : i < 4903 then
                    checkRangeFast_sound clean01_node_chk_10 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_11 (by omega) (by omega)
          else
            if h : i < 9154 then
              if h : i < 6705 then
                if h : i < 5776 then
                  checkRangeFast_sound clean01_node_chk_12 (by omega) (by omega)
                else
                  if h : i < 6212 then
                    checkRangeFast_sound clean01_node_chk_13 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_14 (by omega) (by omega)
              else
                if h : i < 7480 then
                  checkRangeFast_sound clean01_node_chk_15 (by omega) (by omega)
                else
                  if h : i < 8695 then
                    checkRangeFast_sound clean01_node_chk_16 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_17 (by omega) (by omega)
            else
              if h : i < 10575 then
                if h : i < 9629 then
                  checkRangeFast_sound clean01_node_chk_18 (by omega) (by omega)
                else
                  if h : i < 10099 then
                    checkRangeFast_sound clean01_node_chk_19 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_20 (by omega) (by omega)
              else
                if h : i < 11228 then
                  checkRangeFast_sound clean01_node_chk_21 (by omega) (by omega)
                else
                  if h : i < 13041 then
                    checkRangeFast_sound clean01_node_chk_22 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_23 (by omega) (by omega)
        else
          if h : i < 22511 then
            if h : i < 17662 then
              if h : i < 14789 then
                if h : i < 13914 then
                  checkRangeFast_sound clean01_node_chk_24 (by omega) (by omega)
                else
                  if h : i < 14352 then
                    checkRangeFast_sound clean01_node_chk_25 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_26 (by omega) (by omega)
              else
                if h : i < 15313 then
                  checkRangeFast_sound clean01_node_chk_27 (by omega) (by omega)
                else
                  if h : i < 17231 then
                    checkRangeFast_sound clean01_node_chk_28 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_29 (by omega) (by omega)
            else
              if h : i < 18968 then
                if h : i < 18095 then
                  checkRangeFast_sound clean01_node_chk_30 (by omega) (by omega)
                else
                  if h : i < 18530 then
                    checkRangeFast_sound clean01_node_chk_31 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_32 (by omega) (by omega)
              else
                if h : i < 19477 then
                  checkRangeFast_sound clean01_node_chk_33 (by omega) (by omega)
                else
                  if h : i < 21622 then
                    checkRangeFast_sound clean01_node_chk_34 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_35 (by omega) (by omega)
          else
            if h : i < 27155 then
              if h : i < 24994 then
                if h : i < 23335 then
                  checkRangeFast_sound clean01_node_chk_36 (by omega) (by omega)
                else
                  if h : i < 24124 then
                    checkRangeFast_sound clean01_node_chk_37 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_38 (by omega) (by omega)
              else
                if h : i < 25987 then
                  checkRangeFast_sound clean01_node_chk_39 (by omega) (by omega)
                else
                  if h : i < 26554 then
                    checkRangeFast_sound clean01_node_chk_40 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_41 (by omega) (by omega)
            else
              if h : i < 30526 then
                if h : i < 27793 then
                  checkRangeFast_sound clean01_node_chk_42 (by omega) (by omega)
                else
                  if h : i < 30005 then
                    checkRangeFast_sound clean01_node_chk_43 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_44 (by omega) (by omega)
              else
                if h : i < 31924 then
                  if h : i < 31225 then
                    checkRangeFast_sound clean01_node_chk_45 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_46 (by omega) (by omega)
                else
                  if h : i < 33836 then
                    checkRangeFast_sound clean01_node_chk_47 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_48 (by omega) (by omega)
      else
        if h : i < 60265 then
          if h : i < 47480 then
            if h : i < 40179 then
              if h : i < 37470 then
                if h : i < 35352 then
                  checkRangeFast_sound clean01_node_chk_49 (by omega) (by omega)
                else
                  if h : i < 36049 then
                    checkRangeFast_sound clean01_node_chk_50 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_51 (by omega) (by omega)
              else
                if h : i < 38826 then
                  checkRangeFast_sound clean01_node_chk_52 (by omega) (by omega)
                else
                  if h : i < 39480 then
                    checkRangeFast_sound clean01_node_chk_53 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_54 (by omega) (by omega)
            else
              if h : i < 43946 then
                if h : i < 41094 then
                  checkRangeFast_sound clean01_node_chk_55 (by omega) (by omega)
                else
                  if h : i < 43215 then
                    checkRangeFast_sound clean01_node_chk_56 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_57 (by omega) (by omega)
              else
                if h : i < 44654 then
                  checkRangeFast_sound clean01_node_chk_58 (by omega) (by omega)
                else
                  if h : i < 45431 then
                    checkRangeFast_sound clean01_node_chk_59 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_60 (by omega) (by omega)
          else
            if h : i < 53187 then
              if h : i < 49690 then
                if h : i < 48207 then
                  checkRangeFast_sound clean01_node_chk_61 (by omega) (by omega)
                else
                  if h : i < 48923 then
                    checkRangeFast_sound clean01_node_chk_62 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_63 (by omega) (by omega)
              else
                if h : i < 51740 then
                  checkRangeFast_sound clean01_node_chk_64 (by omega) (by omega)
                else
                  if h : i < 52474 then
                    checkRangeFast_sound clean01_node_chk_65 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_66 (by omega) (by omega)
            else
              if h : i < 56740 then
                if h : i < 53954 then
                  checkRangeFast_sound clean01_node_chk_67 (by omega) (by omega)
                else
                  if h : i < 55997 then
                    checkRangeFast_sound clean01_node_chk_68 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_69 (by omega) (by omega)
              else
                if h : i < 57453 then
                  checkRangeFast_sound clean01_node_chk_70 (by omega) (by omega)
                else
                  if h : i < 58216 then
                    checkRangeFast_sound clean01_node_chk_71 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_72 (by omega) (by omega)
        else
          if h : i < 73047 then
            if h : i < 65984 then
              if h : i < 62477 then
                if h : i < 61010 then
                  checkRangeFast_sound clean01_node_chk_73 (by omega) (by omega)
                else
                  if h : i < 61718 then
                    checkRangeFast_sound clean01_node_chk_74 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_75 (by omega) (by omega)
              else
                if h : i < 64530 then
                  checkRangeFast_sound clean01_node_chk_76 (by omega) (by omega)
                else
                  if h : i < 65275 then
                    checkRangeFast_sound clean01_node_chk_77 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_78 (by omega) (by omega)
            else
              if h : i < 69538 then
                if h : i < 66730 then
                  checkRangeFast_sound clean01_node_chk_79 (by omega) (by omega)
                else
                  if h : i < 68784 then
                    checkRangeFast_sound clean01_node_chk_80 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_81 (by omega) (by omega)
              else
                if h : i < 70250 then
                  checkRangeFast_sound clean01_node_chk_82 (by omega) (by omega)
                else
                  if h : i < 70991 then
                    checkRangeFast_sound clean01_node_chk_83 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_84 (by omega) (by omega)
          else
            if h : i < 78785 then
              if h : i < 75255 then
                if h : i < 73806 then
                  checkRangeFast_sound clean01_node_chk_85 (by omega) (by omega)
                else
                  if h : i < 74520 then
                    checkRangeFast_sound clean01_node_chk_86 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_87 (by omega) (by omega)
              else
                if h : i < 77309 then
                  checkRangeFast_sound clean01_node_chk_88 (by omega) (by omega)
                else
                  if h : i < 78072 then
                    checkRangeFast_sound clean01_node_chk_89 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_90 (by omega) (by omega)
            else
              if h : i < 82329 then
                if h : i < 79518 then
                  checkRangeFast_sound clean01_node_chk_91 (by omega) (by omega)
                else
                  if h : i < 81568 then
                    checkRangeFast_sound clean01_node_chk_92 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_93 (by omega) (by omega)
              else
                if h : i < 83778 then
                  if h : i < 83049 then
                    checkRangeFast_sound clean01_node_chk_94 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_95 (by omega) (by omega)
                else
                  if h : i < 85820 then
                    checkRangeFast_sound clean01_node_chk_96 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_97 (by omega) (by omega)
    else
      if h : i < 135826 then
        if h : i < 109699 then
          if h : i < 99259 then
            if h : i < 92306 then
              if h : i < 90082 then
                if h : i < 87316 then
                  checkRangeFast_sound clean01_node_chk_98 (by omega) (by omega)
                else
                  if h : i < 88041 then
                    checkRangeFast_sound clean01_node_chk_99 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_100 (by omega) (by omega)
              else
                if h : i < 90863 then
                  checkRangeFast_sound clean01_node_chk_101 (by omega) (by omega)
                else
                  if h : i < 91580 then
                    checkRangeFast_sound clean01_node_chk_102 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_103 (by omega) (by omega)
            else
              if h : i < 95498 then
                if h : i < 94263 then
                  checkRangeFast_sound clean01_node_chk_104 (by omega) (by omega)
                else
                  if h : i < 94806 then
                    checkRangeFast_sound clean01_node_chk_105 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_106 (by omega) (by omega)
              else
                if h : i < 96196 then
                  checkRangeFast_sound clean01_node_chk_107 (by omega) (by omega)
                else
                  if h : i < 98258 then
                    checkRangeFast_sound clean01_node_chk_108 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_109 (by omega) (by omega)
          else
            if h : i < 104112 then
              if h : i < 102456 then
                if h : i < 99972 then
                  checkRangeFast_sound clean01_node_chk_110 (by omega) (by omega)
                else
                  if h : i < 100678 then
                    checkRangeFast_sound clean01_node_chk_111 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_112 (by omega) (by omega)
              else
                if h : i < 103163 then
                  checkRangeFast_sound clean01_node_chk_113 (by omega) (by omega)
                else
                  if h : i < 103636 then
                    checkRangeFast_sound clean01_node_chk_114 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_115 (by omega) (by omega)
            else
              if h : i < 107349 then
                if h : i < 104603 then
                  checkRangeFast_sound clean01_node_chk_116 (by omega) (by omega)
                else
                  if h : i < 105961 then
                    checkRangeFast_sound clean01_node_chk_117 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_118 (by omega) (by omega)
              else
                if h : i < 108013 then
                  checkRangeFast_sound clean01_node_chk_119 (by omega) (by omega)
                else
                  if h : i < 108720 then
                    checkRangeFast_sound clean01_node_chk_120 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_121 (by omega) (by omega)
        else
          if h : i < 122966 then
            if h : i < 116624 then
              if h : i < 112855 then
                if h : i < 111536 then
                  checkRangeFast_sound clean01_node_chk_122 (by omega) (by omega)
                else
                  if h : i < 112161 then
                    checkRangeFast_sound clean01_node_chk_123 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_124 (by omega) (by omega)
              else
                if h : i < 113553 then
                  checkRangeFast_sound clean01_node_chk_125 (by omega) (by omega)
                else
                  if h : i < 115861 then
                    checkRangeFast_sound clean01_node_chk_126 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_127 (by omega) (by omega)
            else
              if h : i < 120132 then
                if h : i < 117334 then
                  checkRangeFast_sound clean01_node_chk_128 (by omega) (by omega)
                else
                  if h : i < 118070 then
                    checkRangeFast_sound clean01_node_chk_129 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_130 (by omega) (by omega)
              else
                if h : i < 121004 then
                  checkRangeFast_sound clean01_node_chk_131 (by omega) (by omega)
                else
                  if h : i < 121830 then
                    checkRangeFast_sound clean01_node_chk_132 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_133 (by omega) (by omega)
          else
            if h : i < 128933 then
              if h : i < 125704 then
                if h : i < 124433 then
                  checkRangeFast_sound clean01_node_chk_134 (by omega) (by omega)
                else
                  if h : i < 124998 then
                    checkRangeFast_sound clean01_node_chk_135 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_136 (by omega) (by omega)
              else
                if h : i < 126467 then
                  checkRangeFast_sound clean01_node_chk_137 (by omega) (by omega)
                else
                  if h : i < 128474 then
                    checkRangeFast_sound clean01_node_chk_138 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_139 (by omega) (by omega)
            else
              if h : i < 132139 then
                if h : i < 129743 then
                  checkRangeFast_sound clean01_node_chk_140 (by omega) (by omega)
                else
                  if h : i < 130562 then
                    checkRangeFast_sound clean01_node_chk_141 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_142 (by omega) (by omega)
              else
                if h : i < 133811 then
                  if h : i < 133141 then
                    checkRangeFast_sound clean01_node_chk_143 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_144 (by omega) (by omega)
                else
                  if h : i < 134507 then
                    checkRangeFast_sound clean01_node_chk_145 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_146 (by omega) (by omega)
      else
        if h : i < 164396 then
          if h : i < 150030 then
            if h : i < 142582 then
              if h : i < 138664 then
                if h : i < 137308 then
                  checkRangeFast_sound clean01_node_chk_147 (by omega) (by omega)
                else
                  if h : i < 137966 then
                    checkRangeFast_sound clean01_node_chk_148 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_149 (by omega) (by omega)
              else
                if h : i < 139578 then
                  checkRangeFast_sound clean01_node_chk_150 (by omega) (by omega)
                else
                  if h : i < 141741 then
                    checkRangeFast_sound clean01_node_chk_151 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_152 (by omega) (by omega)
            else
              if h : i < 146342 then
                if h : i < 143402 then
                  checkRangeFast_sound clean01_node_chk_153 (by omega) (by omega)
                else
                  if h : i < 144967 then
                    checkRangeFast_sound clean01_node_chk_154 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_155 (by omega) (by omega)
              else
                if h : i < 147162 then
                  checkRangeFast_sound clean01_node_chk_156 (by omega) (by omega)
                else
                  if h : i < 147989 then
                    checkRangeFast_sound clean01_node_chk_157 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_158 (by omega) (by omega)
          else
            if h : i < 156277 then
              if h : i < 152539 then
                if h : i < 150871 then
                  checkRangeFast_sound clean01_node_chk_159 (by omega) (by omega)
                else
                  if h : i < 151691 then
                    checkRangeFast_sound clean01_node_chk_160 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_161 (by omega) (by omega)
              else
                if h : i < 154624 then
                  checkRangeFast_sound clean01_node_chk_162 (by omega) (by omega)
                else
                  if h : i < 155455 then
                    checkRangeFast_sound clean01_node_chk_163 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_164 (by omega) (by omega)
            else
              if h : i < 160041 then
                if h : i < 157921 then
                  checkRangeFast_sound clean01_node_chk_165 (by omega) (by omega)
                else
                  if h : i < 159224 then
                    checkRangeFast_sound clean01_node_chk_166 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_167 (by omega) (by omega)
              else
                if h : i < 162795 then
                  if h : i < 160862 then
                    checkRangeFast_sound clean01_node_chk_168 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_169 (by omega) (by omega)
                else
                  if h : i < 163365 then
                    checkRangeFast_sound clean01_node_chk_170 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_171 (by omega) (by omega)
        else
          if h : i < 179852 then
            if h : i < 172668 then
              if h : i < 168596 then
                if h : i < 165711 then
                  checkRangeFast_sound clean01_node_chk_172 (by omega) (by omega)
                else
                  if h : i < 167566 then
                    checkRangeFast_sound clean01_node_chk_173 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_174 (by omega) (by omega)
              else
                if h : i < 169976 then
                  checkRangeFast_sound clean01_node_chk_175 (by omega) (by omega)
                else
                  if h : i < 171850 then
                    checkRangeFast_sound clean01_node_chk_176 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_177 (by omega) (by omega)
            else
              if h : i < 176219 then
                if h : i < 173619 then
                  checkRangeFast_sound clean01_node_chk_178 (by omega) (by omega)
                else
                  if h : i < 175640 then
                    checkRangeFast_sound clean01_node_chk_179 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_180 (by omega) (by omega)
              else
                if h : i < 176915 then
                  checkRangeFast_sound clean01_node_chk_181 (by omega) (by omega)
                else
                  if h : i < 177613 then
                    checkRangeFast_sound clean01_node_chk_182 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_183 (by omega) (by omega)
          else
            if h : i < 187329 then
              if h : i < 183082 then
                if h : i < 180791 then
                  checkRangeFast_sound clean01_node_chk_184 (by omega) (by omega)
                else
                  if h : i < 181628 then
                    checkRangeFast_sound clean01_node_chk_185 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_186 (by omega) (by omega)
              else
                if h : i < 184848 then
                  checkRangeFast_sound clean01_node_chk_187 (by omega) (by omega)
                else
                  if h : i < 185873 then
                    checkRangeFast_sound clean01_node_chk_188 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_189 (by omega) (by omega)
            else
              if h : i < 191581 then
                if h : i < 189119 then
                  checkRangeFast_sound clean01_node_chk_190 (by omega) (by omega)
                else
                  if h : i < 190146 then
                    checkRangeFast_sound clean01_node_chk_191 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_192 (by omega) (by omega)
              else
                if h : i < 194418 then
                  if h : i < 193391 then
                    checkRangeFast_sound clean01_node_chk_193 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_194 (by omega) (by omega)
                else
                  if h : i < 195830 then
                    checkRangeFast_sound clean01_node_chk_195 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_196 (by omega) (by omega)
  else
    if h : i < 355447 then
      if h : i < 265357 then
        if h : i < 232161 then
          if h : i < 215608 then
            if h : i < 206165 then
              if h : i < 201970 then
                if h : i < 198704 then
                  checkRangeFast_sound clean01_node_chk_197 (by omega) (by omega)
                else
                  if h : i < 200132 then
                    checkRangeFast_sound clean01_node_chk_198 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_199 (by omega) (by omega)
              else
                if h : i < 202993 then
                  checkRangeFast_sound clean01_node_chk_200 (by omega) (by omega)
                else
                  if h : i < 204433 then
                    checkRangeFast_sound clean01_node_chk_201 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_202 (by omega) (by omega)
            else
              if h : i < 210094 then
                if h : i < 207199 then
                  checkRangeFast_sound clean01_node_chk_203 (by omega) (by omega)
                else
                  if h : i < 208687 then
                    checkRangeFast_sound clean01_node_chk_204 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_205 (by omega) (by omega)
              else
                if h : i < 212148 then
                  checkRangeFast_sound clean01_node_chk_206 (by omega) (by omega)
                else
                  if h : i < 214248 then
                    checkRangeFast_sound clean01_node_chk_207 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_208 (by omega) (by omega)
          else
            if h : i < 226604 then
              if h : i < 221108 then
                if h : i < 218450 then
                  checkRangeFast_sound clean01_node_chk_209 (by omega) (by omega)
                else
                  if h : i < 219710 then
                    checkRangeFast_sound clean01_node_chk_210 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_211 (by omega) (by omega)
              else
                if h : i < 223238 then
                  checkRangeFast_sound clean01_node_chk_212 (by omega) (by omega)
                else
                  if h : i < 224510 then
                    checkRangeFast_sound clean01_node_chk_213 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_214 (by omega) (by omega)
            else
              if h : i < 228287 then
                if h : i < 227338 then
                  checkRangeFast_sound clean01_node_chk_215 (by omega) (by omega)
                else
                  if h : i < 227810 then
                    checkRangeFast_sound clean01_node_chk_216 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_217 (by omega) (by omega)
              else
                if h : i < 228781 then
                  checkRangeFast_sound clean01_node_chk_218 (by omega) (by omega)
                else
                  if h : i < 230801 then
                    checkRangeFast_sound clean01_node_chk_219 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_220 (by omega) (by omega)
        else
          if h : i < 249066 then
            if h : i < 240236 then
              if h : i < 236433 then
                if h : i < 233188 then
                  checkRangeFast_sound clean01_node_chk_221 (by omega) (by omega)
                else
                  if h : i < 235050 then
                    checkRangeFast_sound clean01_node_chk_222 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_223 (by omega) (by omega)
              else
                if h : i < 237460 then
                  checkRangeFast_sound clean01_node_chk_224 (by omega) (by omega)
                else
                  if h : i < 239300 then
                    checkRangeFast_sound clean01_node_chk_225 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_226 (by omega) (by omega)
            else
              if h : i < 244242 then
                if h : i < 241076 then
                  checkRangeFast_sound clean01_node_chk_227 (by omega) (by omega)
                else
                  if h : i < 242254 then
                    checkRangeFast_sound clean01_node_chk_228 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_229 (by omega) (by omega)
              else
                if h : i < 245730 then
                  checkRangeFast_sound clean01_node_chk_230 (by omega) (by omega)
                else
                  if h : i < 248407 then
                    checkRangeFast_sound clean01_node_chk_231 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_232 (by omega) (by omega)
          else
            if h : i < 257036 then
              if h : i < 252956 then
                if h : i < 249884 then
                  checkRangeFast_sound clean01_node_chk_233 (by omega) (by omega)
                else
                  if h : i < 251716 then
                    checkRangeFast_sound clean01_node_chk_234 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_235 (by omega) (by omega)
              else
                if h : i < 253808 then
                  checkRangeFast_sound clean01_node_chk_236 (by omega) (by omega)
                else
                  if h : i < 254810 then
                    checkRangeFast_sound clean01_node_chk_237 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_238 (by omega) (by omega)
            else
              if h : i < 261346 then
                if h : i < 257891 then
                  checkRangeFast_sound clean01_node_chk_239 (by omega) (by omega)
                else
                  if h : i < 259097 then
                    checkRangeFast_sound clean01_node_chk_240 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_241 (by omega) (by omega)
              else
                if h : i < 262814 then
                  if h : i < 261999 then
                    checkRangeFast_sound clean01_node_chk_242 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_243 (by omega) (by omega)
                else
                  if h : i < 263771 then
                    checkRangeFast_sound clean01_node_chk_244 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_245 (by omega) (by omega)
      else
        if h : i < 308872 then
          if h : i < 284543 then
            if h : i < 273743 then
              if h : i < 268305 then
                if h : i < 266044 then
                  checkRangeFast_sound clean01_node_chk_246 (by omega) (by omega)
                else
                  if h : i < 266864 then
                    checkRangeFast_sound clean01_node_chk_247 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_248 (by omega) (by omega)
              else
                if h : i < 270357 then
                  checkRangeFast_sound clean01_node_chk_249 (by omega) (by omega)
                else
                  if h : i < 271630 then
                    checkRangeFast_sound clean01_node_chk_250 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_251 (by omega) (by omega)
            else
              if h : i < 279163 then
                if h : i < 274495 then
                  checkRangeFast_sound clean01_node_chk_252 (by omega) (by omega)
                else
                  if h : i < 277269 then
                    checkRangeFast_sound clean01_node_chk_253 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_254 (by omega) (by omega)
              else
                if h : i < 281234 then
                  checkRangeFast_sound clean01_node_chk_255 (by omega) (by omega)
                else
                  if h : i < 283262 then
                    checkRangeFast_sound clean01_node_chk_256 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_257 (by omega) (by omega)
          else
            if h : i < 296184 then
              if h : i < 290266 then
                if h : i < 286734 then
                  checkRangeFast_sound clean01_node_chk_258 (by omega) (by omega)
                else
                  if h : i < 287368 then
                    checkRangeFast_sound clean01_node_chk_259 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_260 (by omega) (by omega)
              else
                if h : i < 292083 then
                  checkRangeFast_sound clean01_node_chk_261 (by omega) (by omega)
                else
                  if h : i < 294231 then
                    checkRangeFast_sound clean01_node_chk_262 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_263 (by omega) (by omega)
            else
              if h : i < 302524 then
                if h : i < 298196 then
                  checkRangeFast_sound clean01_node_chk_264 (by omega) (by omega)
                else
                  if h : i < 300474 then
                    checkRangeFast_sound clean01_node_chk_265 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_266 (by omega) (by omega)
              else
                if h : i < 304635 then
                  checkRangeFast_sound clean01_node_chk_267 (by omega) (by omega)
                else
                  if h : i < 306491 then
                    checkRangeFast_sound clean01_node_chk_268 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_269 (by omega) (by omega)
        else
          if h : i < 330464 then
            if h : i < 321789 then
              if h : i < 315113 then
                if h : i < 310804 then
                  checkRangeFast_sound clean01_node_chk_270 (by omega) (by omega)
                else
                  if h : i < 313172 then
                    checkRangeFast_sound clean01_node_chk_271 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_272 (by omega) (by omega)
              else
                if h : i < 317481 then
                  checkRangeFast_sound clean01_node_chk_273 (by omega) (by omega)
                else
                  if h : i < 319438 then
                    checkRangeFast_sound clean01_node_chk_274 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_275 (by omega) (by omega)
            else
              if h : i < 326403 then
                if h : i < 323770 then
                  checkRangeFast_sound clean01_node_chk_276 (by omega) (by omega)
                else
                  if h : i < 325626 then
                    checkRangeFast_sound clean01_node_chk_277 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_278 (by omega) (by omega)
              else
                if h : i < 327263 then
                  checkRangeFast_sound clean01_node_chk_279 (by omega) (by omega)
                else
                  if h : i < 329756 then
                    checkRangeFast_sound clean01_node_chk_280 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_281 (by omega) (by omega)
          else
            if h : i < 339743 then
              if h : i < 334722 then
                if h : i < 331527 then
                  checkRangeFast_sound clean01_node_chk_282 (by omega) (by omega)
                else
                  if h : i < 334053 then
                    checkRangeFast_sound clean01_node_chk_283 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_284 (by omega) (by omega)
              else
                if h : i < 335578 then
                  checkRangeFast_sound clean01_node_chk_285 (by omega) (by omega)
                else
                  if h : i < 337962 then
                    checkRangeFast_sound clean01_node_chk_286 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_287 (by omega) (by omega)
            else
              if h : i < 346867 then
                if h : i < 342584 then
                  checkRangeFast_sound clean01_node_chk_288 (by omega) (by omega)
                else
                  if h : i < 344040 then
                    checkRangeFast_sound clean01_node_chk_289 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_290 (by omega) (by omega)
              else
                if h : i < 351150 then
                  if h : i < 348332 then
                    checkRangeFast_sound clean01_node_chk_291 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_292 (by omega) (by omega)
                else
                  if h : i < 352623 then
                    checkRangeFast_sound clean01_node_chk_293 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_294 (by omega) (by omega)
    else
      if h : i < 479585 then
        if h : i < 414116 then
          if h : i < 382655 then
            if h : i < 367378 then
              if h : i < 359712 then
                if h : i < 356321 then
                  checkRangeFast_sound clean01_node_chk_295 (by omega) (by omega)
                else
                  if h : i < 357171 then
                    checkRangeFast_sound clean01_node_chk_296 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_297 (by omega) (by omega)
              else
                if h : i < 362079 then
                  checkRangeFast_sound clean01_node_chk_298 (by omega) (by omega)
                else
                  if h : i < 364424 then
                    checkRangeFast_sound clean01_node_chk_299 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_300 (by omega) (by omega)
            else
              if h : i < 374985 then
                if h : i < 369684 then
                  checkRangeFast_sound clean01_node_chk_301 (by omega) (by omega)
                else
                  if h : i < 372579 then
                    checkRangeFast_sound clean01_node_chk_302 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_303 (by omega) (by omega)
              else
                if h : i < 377301 then
                  checkRangeFast_sound clean01_node_chk_304 (by omega) (by omega)
                else
                  if h : i < 380288 then
                    checkRangeFast_sound clean01_node_chk_305 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_306 (by omega) (by omega)
          else
            if h : i < 398385 then
              if h : i < 390325 then
                if h : i < 385459 then
                  checkRangeFast_sound clean01_node_chk_307 (by omega) (by omega)
                else
                  if h : i < 387958 then
                    checkRangeFast_sound clean01_node_chk_308 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_309 (by omega) (by omega)
              else
                if h : i < 393318 then
                  checkRangeFast_sound clean01_node_chk_310 (by omega) (by omega)
                else
                  if h : i < 395685 then
                    checkRangeFast_sound clean01_node_chk_311 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_312 (by omega) (by omega)
            else
              if h : i < 406450 then
                if h : i < 401045 then
                  checkRangeFast_sound clean01_node_chk_313 (by omega) (by omega)
                else
                  if h : i < 403457 then
                    checkRangeFast_sound clean01_node_chk_314 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_315 (by omega) (by omega)
              else
                if h : i < 408756 then
                  checkRangeFast_sound clean01_node_chk_316 (by omega) (by omega)
                else
                  if h : i < 411341 then
                    checkRangeFast_sound clean01_node_chk_317 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_318 (by omega) (by omega)
        else
          if h : i < 445445 then
            if h : i < 429571 then
              if h : i < 421843 then
                if h : i < 416483 then
                  checkRangeFast_sound clean01_node_chk_319 (by omega) (by omega)
                else
                  if h : i < 419476 then
                    checkRangeFast_sound clean01_node_chk_320 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_321 (by omega) (by omega)
              else
                if h : i < 424316 then
                  checkRangeFast_sound clean01_node_chk_322 (by omega) (by omega)
                else
                  if h : i < 427204 then
                    checkRangeFast_sound clean01_node_chk_323 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_324 (by omega) (by omega)
            else
              if h : i < 437302 then
                if h : i < 432509 then
                  checkRangeFast_sound clean01_node_chk_325 (by omega) (by omega)
                else
                  if h : i < 434935 then
                    checkRangeFast_sound clean01_node_chk_326 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_327 (by omega) (by omega)
              else
                if h : i < 440295 then
                  checkRangeFast_sound clean01_node_chk_328 (by omega) (by omega)
                else
                  if h : i < 442662 then
                    checkRangeFast_sound clean01_node_chk_329 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_330 (by omega) (by omega)
          else
            if h : i < 461287 then
              if h : i < 453472 then
                if h : i < 448069 then
                  checkRangeFast_sound clean01_node_chk_331 (by omega) (by omega)
                else
                  if h : i < 450480 then
                    checkRangeFast_sound clean01_node_chk_332 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_333 (by omega) (by omega)
              else
                if h : i < 455883 then
                  checkRangeFast_sound clean01_node_chk_334 (by omega) (by omega)
                else
                  if h : i < 458457 then
                    checkRangeFast_sound clean01_node_chk_335 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_336 (by omega) (by omega)
            else
              if h : i < 468942 then
                if h : i < 463698 then
                  checkRangeFast_sound clean01_node_chk_337 (by omega) (by omega)
                else
                  if h : i < 466690 then
                    checkRangeFast_sound clean01_node_chk_338 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_339 (by omega) (by omega)
              else
                if h : i < 474189 then
                  if h : i < 471397 then
                    checkRangeFast_sound clean01_node_chk_340 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_341 (by omega) (by omega)
                else
                  if h : i < 476595 then
                    checkRangeFast_sound clean01_node_chk_342 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_343 (by omega) (by omega)
      else
        if h : i < 548247 then
          if h : i < 512212 then
            if h : i < 495870 then
              if h : i < 487859 then
                if h : i < 482198 then
                  checkRangeFast_sound clean01_node_chk_344 (by omega) (by omega)
                else
                  if h : i < 484867 then
                    checkRangeFast_sound clean01_node_chk_345 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_346 (by omega) (by omega)
              else
                if h : i < 490472 then
                  checkRangeFast_sound clean01_node_chk_347 (by omega) (by omega)
                else
                  if h : i < 492923 then
                    checkRangeFast_sound clean01_node_chk_348 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_349 (by omega) (by omega)
            else
              if h : i < 504140 then
                if h : i < 498544 then
                  checkRangeFast_sound clean01_node_chk_350 (by omega) (by omega)
                else
                  if h : i < 501302 then
                    checkRangeFast_sound clean01_node_chk_351 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_352 (by omega) (by omega)
              else
                if h : i < 506814 then
                  checkRangeFast_sound clean01_node_chk_353 (by omega) (by omega)
                else
                  if h : i < 509637 then
                    checkRangeFast_sound clean01_node_chk_354 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_355 (by omega) (by omega)
          else
            if h : i < 528831 then
              if h : i < 520552 then
                if h : i < 514886 then
                  checkRangeFast_sound clean01_node_chk_356 (by omega) (by omega)
                else
                  if h : i < 517878 then
                    checkRangeFast_sound clean01_node_chk_357 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_358 (by omega) (by omega)
              else
                if h : i < 523226 then
                  checkRangeFast_sound clean01_node_chk_359 (by omega) (by omega)
                else
                  if h : i < 526218 then
                    checkRangeFast_sound clean01_node_chk_360 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_361 (by omega) (by omega)
            else
              if h : i < 537171 then
                if h : i < 531505 then
                  checkRangeFast_sound clean01_node_chk_362 (by omega) (by omega)
                else
                  if h : i < 534497 then
                    checkRangeFast_sound clean01_node_chk_363 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_364 (by omega) (by omega)
              else
                if h : i < 542837 then
                  if h : i < 539845 then
                    checkRangeFast_sound clean01_node_chk_365 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_366 (by omega) (by omega)
                else
                  if h : i < 545511 then
                    checkRangeFast_sound clean01_node_chk_367 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_368 (by omega) (by omega)
        else
          if h : i < 582850 then
            if h : i < 565408 then
              if h : i < 556715 then
                if h : i < 551178 then
                  checkRangeFast_sound clean01_node_chk_369 (by omega) (by omega)
                else
                  if h : i < 553782 then
                    checkRangeFast_sound clean01_node_chk_370 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_371 (by omega) (by omega)
              else
                if h : i < 559637 then
                  checkRangeFast_sound clean01_node_chk_372 (by omega) (by omega)
                else
                  if h : i < 562500 then
                    checkRangeFast_sound clean01_node_chk_373 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_374 (by omega) (by omega)
            else
              if h : i < 574107 then
                if h : i < 568355 then
                  checkRangeFast_sound clean01_node_chk_375 (by omega) (by omega)
                else
                  if h : i < 571218 then
                    checkRangeFast_sound clean01_node_chk_376 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_377 (by omega) (by omega)
              else
                if h : i < 577075 then
                  checkRangeFast_sound clean01_node_chk_378 (by omega) (by omega)
                else
                  if h : i < 579988 then
                    checkRangeFast_sound clean01_node_chk_379 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_380 (by omega) (by omega)
          else
            if h : i < 600380 then
              if h : i < 591565 then
                if h : i < 585841 then
                  checkRangeFast_sound clean01_node_chk_381 (by omega) (by omega)
                else
                  if h : i < 588703 then
                    checkRangeFast_sound clean01_node_chk_382 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_383 (by omega) (by omega)
              else
                if h : i < 594556 then
                  checkRangeFast_sound clean01_node_chk_384 (by omega) (by omega)
                else
                  if h : i < 597468 then
                    checkRangeFast_sound clean01_node_chk_385 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_386 (by omega) (by omega)
            else
              if h : i < 609084 then
                if h : i < 603371 then
                  checkRangeFast_sound clean01_node_chk_387 (by omega) (by omega)
                else
                  if h : i < 606172 then
                    checkRangeFast_sound clean01_node_chk_388 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_389 (by omega) (by omega)
              else
                if h : i < 614987 then
                  if h : i < 612075 then
                    checkRangeFast_sound clean01_node_chk_390 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_391 (by omega) (by omega)
                else
                  if h : i < 617899 then
                    checkRangeFast_sound clean01_node_chk_392 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_node_chk_393 (by omega) (by omega)

private theorem clean01_vext_all : ∀ i < 122696, (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) i = true := fun i hi =>
  if h : i < 43852 then
    if h : i < 19126 then
      if h : i < 7993 then
        if h : i < 2970 then
          if h : i < 1380 then
            if h : i < 413 then
              if h : i < 169 then
                if h : i < 92 then
                  checkRangeFast_sound clean01_vext_chk_0 (by omega) (by omega)
                else
                  if h : i < 130 then
                    checkRangeFast_sound clean01_vext_chk_1 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_2 (by omega) (by omega)
              else
                if h : i < 273 then
                  if h : i < 223 then
                    checkRangeFast_sound clean01_vext_chk_3 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_4 (by omega) (by omega)
                else
                  if h : i < 316 then
                    checkRangeFast_sound clean01_vext_chk_5 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_6 (by omega) (by omega)
            else
              if h : i < 759 then
                if h : i < 513 then
                  checkRangeFast_sound clean01_vext_chk_7 (by omega) (by omega)
                else
                  if h : i < 624 then
                    checkRangeFast_sound clean01_vext_chk_8 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_9 (by omega) (by omega)
              else
                if h : i < 1166 then
                  if h : i < 923 then
                    checkRangeFast_sound clean01_vext_chk_10 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_11 (by omega) (by omega)
                else
                  if h : i < 1272 then
                    checkRangeFast_sound clean01_vext_chk_12 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_13 (by omega) (by omega)
          else
            if h : i < 2234 then
              if h : i < 1730 then
                if h : i < 1482 then
                  checkRangeFast_sound clean01_vext_chk_14 (by omega) (by omega)
                else
                  if h : i < 1579 then
                    checkRangeFast_sound clean01_vext_chk_15 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_16 (by omega) (by omega)
              else
                if h : i < 2071 then
                  if h : i < 1912 then
                    checkRangeFast_sound clean01_vext_chk_17 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_18 (by omega) (by omega)
                else
                  if h : i < 2144 then
                    checkRangeFast_sound clean01_vext_chk_19 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_20 (by omega) (by omega)
            else
              if h : i < 2474 then
                if h : i < 2320 then
                  checkRangeFast_sound clean01_vext_chk_21 (by omega) (by omega)
                else
                  if h : i < 2394 then
                    checkRangeFast_sound clean01_vext_chk_22 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_23 (by omega) (by omega)
              else
                if h : i < 2654 then
                  if h : i < 2565 then
                    checkRangeFast_sound clean01_vext_chk_24 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_25 (by omega) (by omega)
                else
                  if h : i < 2794 then
                    checkRangeFast_sound clean01_vext_chk_26 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_27 (by omega) (by omega)
        else
          if h : i < 5010 then
            if h : i < 3789 then
              if h : i < 3401 then
                if h : i < 3103 then
                  checkRangeFast_sound clean01_vext_chk_28 (by omega) (by omega)
                else
                  if h : i < 3313 then
                    checkRangeFast_sound clean01_vext_chk_29 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_30 (by omega) (by omega)
              else
                if h : i < 3602 then
                  if h : i < 3493 then
                    checkRangeFast_sound clean01_vext_chk_31 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_32 (by omega) (by omega)
                else
                  if h : i < 3700 then
                    checkRangeFast_sound clean01_vext_chk_33 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_34 (by omega) (by omega)
            else
              if h : i < 4054 then
                if h : i < 3877 then
                  checkRangeFast_sound clean01_vext_chk_35 (by omega) (by omega)
                else
                  if h : i < 3970 then
                    checkRangeFast_sound clean01_vext_chk_36 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_37 (by omega) (by omega)
              else
                if h : i < 4469 then
                  if h : i < 4222 then
                    checkRangeFast_sound clean01_vext_chk_38 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_39 (by omega) (by omega)
                else
                  if h : i < 4798 then
                    checkRangeFast_sound clean01_vext_chk_40 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_41 (by omega) (by omega)
          else
            if h : i < 6484 then
              if h : i < 5664 then
                if h : i < 5252 then
                  checkRangeFast_sound clean01_vext_chk_42 (by omega) (by omega)
                else
                  if h : i < 5440 then
                    checkRangeFast_sound clean01_vext_chk_43 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_44 (by omega) (by omega)
              else
                if h : i < 6047 then
                  if h : i < 5849 then
                    checkRangeFast_sound clean01_vext_chk_45 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_46 (by omega) (by omega)
                else
                  if h : i < 6262 then
                    checkRangeFast_sound clean01_vext_chk_47 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_48 (by omega) (by omega)
            else
              if h : i < 7122 then
                if h : i < 6689 then
                  checkRangeFast_sound clean01_vext_chk_49 (by omega) (by omega)
                else
                  if h : i < 6894 then
                    checkRangeFast_sound clean01_vext_chk_50 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_51 (by omega) (by omega)
              else
                if h : i < 7559 then
                  if h : i < 7346 then
                    checkRangeFast_sound clean01_vext_chk_52 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_53 (by omega) (by omega)
                else
                  if h : i < 7766 then
                    checkRangeFast_sound clean01_vext_chk_54 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_55 (by omega) (by omega)
      else
        if h : i < 14185 then
          if h : i < 10970 then
            if h : i < 9455 then
              if h : i < 8625 then
                if h : i < 8215 then
                  checkRangeFast_sound clean01_vext_chk_56 (by omega) (by omega)
                else
                  if h : i < 8421 then
                    checkRangeFast_sound clean01_vext_chk_57 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_58 (by omega) (by omega)
              else
                if h : i < 9046 then
                  if h : i < 8854 then
                    checkRangeFast_sound clean01_vext_chk_59 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_60 (by omega) (by omega)
                else
                  if h : i < 9251 then
                    checkRangeFast_sound clean01_vext_chk_61 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_62 (by omega) (by omega)
            else
              if h : i < 10053 then
                if h : i < 9645 then
                  checkRangeFast_sound clean01_vext_chk_63 (by omega) (by omega)
                else
                  if h : i < 9856 then
                    checkRangeFast_sound clean01_vext_chk_64 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_65 (by omega) (by omega)
              else
                if h : i < 10448 then
                  if h : i < 10219 then
                    checkRangeFast_sound clean01_vext_chk_66 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_67 (by omega) (by omega)
                else
                  if h : i < 10764 then
                    checkRangeFast_sound clean01_vext_chk_68 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_69 (by omega) (by omega)
          else
            if h : i < 13301 then
              if h : i < 11576 then
                if h : i < 11199 then
                  checkRangeFast_sound clean01_vext_chk_70 (by omega) (by omega)
                else
                  if h : i < 11401 then
                    checkRangeFast_sound clean01_vext_chk_71 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_72 (by omega) (by omega)
              else
                if h : i < 12104 then
                  if h : i < 11755 then
                    checkRangeFast_sound clean01_vext_chk_73 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_74 (by omega) (by omega)
                else
                  if h : i < 12628 then
                    checkRangeFast_sound clean01_vext_chk_75 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_76 (by omega) (by omega)
            else
              if h : i < 13768 then
                if h : i < 13637 then
                  checkRangeFast_sound clean01_vext_chk_77 (by omega) (by omega)
                else
                  if h : i < 13695 then
                    checkRangeFast_sound clean01_vext_chk_78 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_79 (by omega) (by omega)
              else
                if h : i < 13927 then
                  if h : i < 13843 then
                    checkRangeFast_sound clean01_vext_chk_80 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_81 (by omega) (by omega)
                else
                  if h : i < 14048 then
                    checkRangeFast_sound clean01_vext_chk_82 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_83 (by omega) (by omega)
        else
          if h : i < 16457 then
            if h : i < 15461 then
              if h : i < 14748 then
                if h : i < 14441 then
                  checkRangeFast_sound clean01_vext_chk_84 (by omega) (by omega)
                else
                  if h : i < 14589 then
                    checkRangeFast_sound clean01_vext_chk_85 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_86 (by omega) (by omega)
              else
                if h : i < 15214 then
                  if h : i < 14973 then
                    checkRangeFast_sound clean01_vext_chk_87 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_88 (by omega) (by omega)
                else
                  if h : i < 15340 then
                    checkRangeFast_sound clean01_vext_chk_89 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_90 (by omega) (by omega)
            else
              if h : i < 15950 then
                if h : i < 15603 then
                  checkRangeFast_sound clean01_vext_chk_91 (by omega) (by omega)
                else
                  if h : i < 15804 then
                    checkRangeFast_sound clean01_vext_chk_92 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_93 (by omega) (by omega)
              else
                if h : i < 16260 then
                  if h : i < 16106 then
                    checkRangeFast_sound clean01_vext_chk_94 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_95 (by omega) (by omega)
                else
                  if h : i < 16378 then
                    checkRangeFast_sound clean01_vext_chk_96 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_97 (by omega) (by omega)
          else
            if h : i < 17856 then
              if h : i < 16877 then
                if h : i < 16566 then
                  checkRangeFast_sound clean01_vext_chk_98 (by omega) (by omega)
                else
                  if h : i < 16699 then
                    checkRangeFast_sound clean01_vext_chk_99 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_100 (by omega) (by omega)
              else
                if h : i < 17337 then
                  if h : i < 17158 then
                    checkRangeFast_sound clean01_vext_chk_101 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_102 (by omega) (by omega)
                else
                  if h : i < 17574 then
                    checkRangeFast_sound clean01_vext_chk_103 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_104 (by omega) (by omega)
            else
              if h : i < 18347 then
                if h : i < 18004 then
                  checkRangeFast_sound clean01_vext_chk_105 (by omega) (by omega)
                else
                  if h : i < 18155 then
                    checkRangeFast_sound clean01_vext_chk_106 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_107 (by omega) (by omega)
              else
                if h : i < 18750 then
                  if h : i < 18587 then
                    checkRangeFast_sound clean01_vext_chk_108 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_109 (by omega) (by omega)
                else
                  if h : i < 18926 then
                    checkRangeFast_sound clean01_vext_chk_110 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_111 (by omega) (by omega)
    else
      if h : i < 31062 then
        if h : i < 24488 then
          if h : i < 21818 then
            if h : i < 20381 then
              if h : i < 19564 then
                if h : i < 19273 then
                  checkRangeFast_sound clean01_vext_chk_112 (by omega) (by omega)
                else
                  if h : i < 19404 then
                    checkRangeFast_sound clean01_vext_chk_113 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_114 (by omega) (by omega)
              else
                if h : i < 19849 then
                  if h : i < 19716 then
                    checkRangeFast_sound clean01_vext_chk_115 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_116 (by omega) (by omega)
                else
                  if h : i < 20092 then
                    checkRangeFast_sound clean01_vext_chk_117 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_118 (by omega) (by omega)
            else
              if h : i < 21100 then
                if h : i < 20551 then
                  checkRangeFast_sound clean01_vext_chk_119 (by omega) (by omega)
                else
                  if h : i < 20860 then
                    checkRangeFast_sound clean01_vext_chk_120 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_121 (by omega) (by omega)
              else
                if h : i < 21401 then
                  if h : i < 21263 then
                    checkRangeFast_sound clean01_vext_chk_122 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_123 (by omega) (by omega)
                else
                  if h : i < 21614 then
                    checkRangeFast_sound clean01_vext_chk_124 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_125 (by omega) (by omega)
          else
            if h : i < 23139 then
              if h : i < 22457 then
                if h : i < 22058 then
                  checkRangeFast_sound clean01_vext_chk_126 (by omega) (by omega)
                else
                  if h : i < 22263 then
                    checkRangeFast_sound clean01_vext_chk_127 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_128 (by omega) (by omega)
              else
                if h : i < 22781 then
                  if h : i < 22620 then
                    checkRangeFast_sound clean01_vext_chk_129 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_130 (by omega) (by omega)
                else
                  if h : i < 22941 then
                    checkRangeFast_sound clean01_vext_chk_131 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_132 (by omega) (by omega)
            else
              if h : i < 23696 then
                if h : i < 23328 then
                  checkRangeFast_sound clean01_vext_chk_133 (by omega) (by omega)
                else
                  if h : i < 23523 then
                    checkRangeFast_sound clean01_vext_chk_134 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_135 (by omega) (by omega)
              else
                if h : i < 24103 then
                  if h : i < 23899 then
                    checkRangeFast_sound clean01_vext_chk_136 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_137 (by omega) (by omega)
                else
                  if h : i < 24307 then
                    checkRangeFast_sound clean01_vext_chk_138 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_139 (by omega) (by omega)
        else
          if h : i < 28167 then
            if h : i < 26676 then
              if h : i < 26054 then
                if h : i < 25010 then
                  checkRangeFast_sound clean01_vext_chk_140 (by omega) (by omega)
                else
                  if h : i < 25564 then
                    checkRangeFast_sound clean01_vext_chk_141 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_142 (by omega) (by omega)
              else
                if h : i < 26371 then
                  if h : i < 26248 then
                    checkRangeFast_sound clean01_vext_chk_143 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_144 (by omega) (by omega)
                else
                  if h : i < 26507 then
                    checkRangeFast_sound clean01_vext_chk_145 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_146 (by omega) (by omega)
            else
              if h : i < 27391 then
                if h : i < 26827 then
                  checkRangeFast_sound clean01_vext_chk_147 (by omega) (by omega)
                else
                  if h : i < 27004 then
                    checkRangeFast_sound clean01_vext_chk_148 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_149 (by omega) (by omega)
              else
                if h : i < 27815 then
                  if h : i < 27544 then
                    checkRangeFast_sound clean01_vext_chk_150 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_151 (by omega) (by omega)
                else
                  if h : i < 28012 then
                    checkRangeFast_sound clean01_vext_chk_152 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_153 (by omega) (by omega)
          else
            if h : i < 29596 then
              if h : i < 28644 then
                if h : i < 28308 then
                  checkRangeFast_sound clean01_vext_chk_154 (by omega) (by omega)
                else
                  if h : i < 28467 then
                    checkRangeFast_sound clean01_vext_chk_155 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_156 (by omega) (by omega)
              else
                if h : i < 29027 then
                  if h : i < 28821 then
                    checkRangeFast_sound clean01_vext_chk_157 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_158 (by omega) (by omega)
                else
                  if h : i < 29332 then
                    checkRangeFast_sound clean01_vext_chk_159 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_160 (by omega) (by omega)
            else
              if h : i < 30194 then
                if h : i < 29855 then
                  checkRangeFast_sound clean01_vext_chk_161 (by omega) (by omega)
                else
                  if h : i < 30028 then
                    checkRangeFast_sound clean01_vext_chk_162 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_163 (by omega) (by omega)
              else
                if h : i < 30571 then
                  if h : i < 30383 then
                    checkRangeFast_sound clean01_vext_chk_164 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_165 (by omega) (by omega)
                else
                  if h : i < 30861 then
                    checkRangeFast_sound clean01_vext_chk_166 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_167 (by omega) (by omega)
      else
        if h : i < 37712 then
          if h : i < 34084 then
            if h : i < 32723 then
              if h : i < 31745 then
                if h : i < 31240 then
                  checkRangeFast_sound clean01_vext_chk_168 (by omega) (by omega)
                else
                  if h : i < 31521 then
                    checkRangeFast_sound clean01_vext_chk_169 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_170 (by omega) (by omega)
              else
                if h : i < 32285 then
                  if h : i < 32100 then
                    checkRangeFast_sound clean01_vext_chk_171 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_172 (by omega) (by omega)
                else
                  if h : i < 32505 then
                    checkRangeFast_sound clean01_vext_chk_173 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_174 (by omega) (by omega)
            else
              if h : i < 33199 then
                if h : i < 32912 then
                  checkRangeFast_sound clean01_vext_chk_175 (by omega) (by omega)
                else
                  if h : i < 33054 then
                    checkRangeFast_sound clean01_vext_chk_176 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_177 (by omega) (by omega)
              else
                if h : i < 33539 then
                  if h : i < 33355 then
                    checkRangeFast_sound clean01_vext_chk_178 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_179 (by omega) (by omega)
                else
                  if h : i < 33799 then
                    checkRangeFast_sound clean01_vext_chk_180 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_181 (by omega) (by omega)
          else
            if h : i < 35868 then
              if h : i < 34718 then
                if h : i < 34282 then
                  checkRangeFast_sound clean01_vext_chk_182 (by omega) (by omega)
                else
                  if h : i < 34524 then
                    checkRangeFast_sound clean01_vext_chk_183 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_184 (by omega) (by omega)
              else
                if h : i < 35182 then
                  if h : i < 34932 then
                    checkRangeFast_sound clean01_vext_chk_185 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_186 (by omega) (by omega)
                else
                  if h : i < 35528 then
                    checkRangeFast_sound clean01_vext_chk_187 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_188 (by omega) (by omega)
            else
              if h : i < 36828 then
                if h : i < 36136 then
                  checkRangeFast_sound clean01_vext_chk_189 (by omega) (by omega)
                else
                  if h : i < 36515 then
                    checkRangeFast_sound clean01_vext_chk_190 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_191 (by omega) (by omega)
              else
                if h : i < 37278 then
                  if h : i < 37054 then
                    checkRangeFast_sound clean01_vext_chk_192 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_193 (by omega) (by omega)
                else
                  if h : i < 37506 then
                    checkRangeFast_sound clean01_vext_chk_194 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_195 (by omega) (by omega)
        else
          if h : i < 40852 then
            if h : i < 39089 then
              if h : i < 38206 then
                if h : i < 37909 then
                  checkRangeFast_sound clean01_vext_chk_196 (by omega) (by omega)
                else
                  if h : i < 38071 then
                    checkRangeFast_sound clean01_vext_chk_197 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_198 (by omega) (by omega)
              else
                if h : i < 38591 then
                  if h : i < 38425 then
                    checkRangeFast_sound clean01_vext_chk_199 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_200 (by omega) (by omega)
                else
                  if h : i < 38823 then
                    checkRangeFast_sound clean01_vext_chk_201 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_202 (by omega) (by omega)
            else
              if h : i < 40055 then
                if h : i < 39442 then
                  checkRangeFast_sound clean01_vext_chk_203 (by omega) (by omega)
                else
                  if h : i < 39682 then
                    checkRangeFast_sound clean01_vext_chk_204 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_205 (by omega) (by omega)
              else
                if h : i < 40461 then
                  if h : i < 40262 then
                    checkRangeFast_sound clean01_vext_chk_206 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_207 (by omega) (by omega)
                else
                  if h : i < 40643 then
                    checkRangeFast_sound clean01_vext_chk_208 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_209 (by omega) (by omega)
          else
            if h : i < 42580 then
              if h : i < 41433 then
                if h : i < 41024 then
                  checkRangeFast_sound clean01_vext_chk_210 (by omega) (by omega)
                else
                  if h : i < 41160 then
                    checkRangeFast_sound clean01_vext_chk_211 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_212 (by omega) (by omega)
              else
                if h : i < 42019 then
                  if h : i < 41683 then
                    checkRangeFast_sound clean01_vext_chk_213 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_214 (by omega) (by omega)
                else
                  if h : i < 42262 then
                    checkRangeFast_sound clean01_vext_chk_215 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_216 (by omega) (by omega)
            else
              if h : i < 43037 then
                if h : i < 42744 then
                  checkRangeFast_sound clean01_vext_chk_217 (by omega) (by omega)
                else
                  if h : i < 42887 then
                    checkRangeFast_sound clean01_vext_chk_218 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_219 (by omega) (by omega)
              else
                if h : i < 43391 then
                  if h : i < 43180 then
                    checkRangeFast_sound clean01_vext_chk_220 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_221 (by omega) (by omega)
                else
                  if h : i < 43582 then
                    checkRangeFast_sound clean01_vext_chk_222 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_223 (by omega) (by omega)
  else
    if h : i < 72840 then
      if h : i < 56607 then
        if h : i < 49398 then
          if h : i < 46411 then
            if h : i < 45494 then
              if h : i < 44588 then
                if h : i < 44218 then
                  checkRangeFast_sound clean01_vext_chk_224 (by omega) (by omega)
                else
                  if h : i < 44418 then
                    checkRangeFast_sound clean01_vext_chk_225 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_226 (by omega) (by omega)
              else
                if h : i < 45150 then
                  if h : i < 44816 then
                    checkRangeFast_sound clean01_vext_chk_227 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_228 (by omega) (by omega)
                else
                  if h : i < 45356 then
                    checkRangeFast_sound clean01_vext_chk_229 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_230 (by omega) (by omega)
            else
              if h : i < 45912 then
                if h : i < 45631 then
                  checkRangeFast_sound clean01_vext_chk_231 (by omega) (by omega)
                else
                  if h : i < 45792 then
                    checkRangeFast_sound clean01_vext_chk_232 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_233 (by omega) (by omega)
              else
                if h : i < 46198 then
                  if h : i < 46049 then
                    checkRangeFast_sound clean01_vext_chk_234 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_235 (by omega) (by omega)
                else
                  if h : i < 46316 then
                    checkRangeFast_sound clean01_vext_chk_236 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_237 (by omega) (by omega)
          else
            if h : i < 47522 then
              if h : i < 46725 then
                if h : i < 46508 then
                  checkRangeFast_sound clean01_vext_chk_238 (by omega) (by omega)
                else
                  if h : i < 46624 then
                    checkRangeFast_sound clean01_vext_chk_239 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_240 (by omega) (by omega)
              else
                if h : i < 47150 then
                  if h : i < 46849 then
                    checkRangeFast_sound clean01_vext_chk_241 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_242 (by omega) (by omega)
                else
                  if h : i < 47332 then
                    checkRangeFast_sound clean01_vext_chk_243 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_244 (by omega) (by omega)
            else
              if h : i < 48237 then
                if h : i < 47769 then
                  checkRangeFast_sound clean01_vext_chk_245 (by omega) (by omega)
                else
                  if h : i < 47989 then
                    checkRangeFast_sound clean01_vext_chk_246 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_247 (by omega) (by omega)
              else
                if h : i < 48909 then
                  if h : i < 48551 then
                    checkRangeFast_sound clean01_vext_chk_248 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_249 (by omega) (by omega)
                else
                  if h : i < 49178 then
                    checkRangeFast_sound clean01_vext_chk_250 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_251 (by omega) (by omega)
        else
          if h : i < 52541 then
            if h : i < 51191 then
              if h : i < 50338 then
                if h : i < 49653 then
                  checkRangeFast_sound clean01_vext_chk_252 (by omega) (by omega)
                else
                  if h : i < 49976 then
                    checkRangeFast_sound clean01_vext_chk_253 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_254 (by omega) (by omega)
              else
                if h : i < 50763 then
                  if h : i < 50562 then
                    checkRangeFast_sound clean01_vext_chk_255 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_256 (by omega) (by omega)
                else
                  if h : i < 51004 then
                    checkRangeFast_sound clean01_vext_chk_257 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_258 (by omega) (by omega)
            else
              if h : i < 51739 then
                if h : i < 51397 then
                  checkRangeFast_sound clean01_vext_chk_259 (by omega) (by omega)
                else
                  if h : i < 51581 then
                    checkRangeFast_sound clean01_vext_chk_260 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_261 (by omega) (by omega)
              else
                if h : i < 52029 then
                  if h : i < 51905 then
                    checkRangeFast_sound clean01_vext_chk_262 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_263 (by omega) (by omega)
                else
                  if h : i < 52272 then
                    checkRangeFast_sound clean01_vext_chk_264 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_265 (by omega) (by omega)
          else
            if h : i < 54890 then
              if h : i < 53471 then
                if h : i < 52830 then
                  checkRangeFast_sound clean01_vext_chk_266 (by omega) (by omega)
                else
                  if h : i < 53126 then
                    checkRangeFast_sound clean01_vext_chk_267 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_268 (by omega) (by omega)
              else
                if h : i < 54170 then
                  if h : i < 53890 then
                    checkRangeFast_sound clean01_vext_chk_269 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_270 (by omega) (by omega)
                else
                  if h : i < 54496 then
                    checkRangeFast_sound clean01_vext_chk_271 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_272 (by omega) (by omega)
            else
              if h : i < 55684 then
                if h : i < 55176 then
                  checkRangeFast_sound clean01_vext_chk_273 (by omega) (by omega)
                else
                  if h : i < 55445 then
                    checkRangeFast_sound clean01_vext_chk_274 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_275 (by omega) (by omega)
              else
                if h : i < 56158 then
                  if h : i < 55949 then
                    checkRangeFast_sound clean01_vext_chk_276 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_277 (by omega) (by omega)
                else
                  if h : i < 56371 then
                    checkRangeFast_sound clean01_vext_chk_278 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_279 (by omega) (by omega)
      else
        if h : i < 64730 then
          if h : i < 61190 then
            if h : i < 58613 then
              if h : i < 57677 then
                if h : i < 56905 then
                  checkRangeFast_sound clean01_vext_chk_280 (by omega) (by omega)
                else
                  if h : i < 57247 then
                    checkRangeFast_sound clean01_vext_chk_281 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_282 (by omega) (by omega)
              else
                if h : i < 58158 then
                  if h : i < 57913 then
                    checkRangeFast_sound clean01_vext_chk_283 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_284 (by omega) (by omega)
                else
                  if h : i < 58355 then
                    checkRangeFast_sound clean01_vext_chk_285 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_286 (by omega) (by omega)
            else
              if h : i < 59795 then
                if h : i < 58927 then
                  checkRangeFast_sound clean01_vext_chk_287 (by omega) (by omega)
                else
                  if h : i < 59315 then
                    checkRangeFast_sound clean01_vext_chk_288 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_289 (by omega) (by omega)
              else
                if h : i < 60564 then
                  if h : i < 60135 then
                    checkRangeFast_sound clean01_vext_chk_290 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_291 (by omega) (by omega)
                else
                  if h : i < 60918 then
                    checkRangeFast_sound clean01_vext_chk_292 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_293 (by omega) (by omega)
          else
            if h : i < 62964 then
              if h : i < 61949 then
                if h : i < 61460 then
                  checkRangeFast_sound clean01_vext_chk_294 (by omega) (by omega)
                else
                  if h : i < 61746 then
                    checkRangeFast_sound clean01_vext_chk_295 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_296 (by omega) (by omega)
              else
                if h : i < 62467 then
                  if h : i < 62163 then
                    checkRangeFast_sound clean01_vext_chk_297 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_298 (by omega) (by omega)
                else
                  if h : i < 62754 then
                    checkRangeFast_sound clean01_vext_chk_299 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_300 (by omega) (by omega)
            else
              if h : i < 63856 then
                if h : i < 63280 then
                  checkRangeFast_sound clean01_vext_chk_301 (by omega) (by omega)
                else
                  if h : i < 63536 then
                    checkRangeFast_sound clean01_vext_chk_302 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_303 (by omega) (by omega)
              else
                if h : i < 64258 then
                  if h : i < 64083 then
                    checkRangeFast_sound clean01_vext_chk_304 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_305 (by omega) (by omega)
                else
                  if h : i < 64484 then
                    checkRangeFast_sound clean01_vext_chk_306 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_307 (by omega) (by omega)
        else
          if h : i < 68734 then
            if h : i < 66852 then
              if h : i < 65643 then
                if h : i < 65027 then
                  checkRangeFast_sound clean01_vext_chk_308 (by omega) (by omega)
                else
                  if h : i < 65333 then
                    checkRangeFast_sound clean01_vext_chk_309 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_310 (by omega) (by omega)
              else
                if h : i < 66152 then
                  if h : i < 65882 then
                    checkRangeFast_sound clean01_vext_chk_311 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_312 (by omega) (by omega)
                else
                  if h : i < 66491 then
                    checkRangeFast_sound clean01_vext_chk_313 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_314 (by omega) (by omega)
            else
              if h : i < 67744 then
                if h : i < 67266 then
                  checkRangeFast_sound clean01_vext_chk_315 (by omega) (by omega)
                else
                  if h : i < 67528 then
                    checkRangeFast_sound clean01_vext_chk_316 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_317 (by omega) (by omega)
              else
                if h : i < 68156 then
                  if h : i < 67960 then
                    checkRangeFast_sound clean01_vext_chk_318 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_319 (by omega) (by omega)
                else
                  if h : i < 68478 then
                    checkRangeFast_sound clean01_vext_chk_320 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_321 (by omega) (by omega)
          else
            if h : i < 70698 then
              if h : i < 69672 then
                if h : i < 69068 then
                  checkRangeFast_sound clean01_vext_chk_322 (by omega) (by omega)
                else
                  if h : i < 69362 then
                    checkRangeFast_sound clean01_vext_chk_323 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_324 (by omega) (by omega)
              else
                if h : i < 70266 then
                  if h : i < 69983 then
                    checkRangeFast_sound clean01_vext_chk_325 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_326 (by omega) (by omega)
                else
                  if h : i < 70489 then
                    checkRangeFast_sound clean01_vext_chk_327 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_328 (by omega) (by omega)
            else
              if h : i < 71649 then
                if h : i < 70956 then
                  checkRangeFast_sound clean01_vext_chk_329 (by omega) (by omega)
                else
                  if h : i < 71132 then
                    checkRangeFast_sound clean01_vext_chk_330 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_331 (by omega) (by omega)
              else
                if h : i < 72424 then
                  if h : i < 72139 then
                    checkRangeFast_sound clean01_vext_chk_332 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_333 (by omega) (by omega)
                else
                  if h : i < 72640 then
                    checkRangeFast_sound clean01_vext_chk_334 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_335 (by omega) (by omega)
    else
      if h : i < 96103 then
        if h : i < 84077 then
          if h : i < 78162 then
            if h : i < 75519 then
              if h : i < 74113 then
                if h : i < 73299 then
                  checkRangeFast_sound clean01_vext_chk_336 (by omega) (by omega)
                else
                  if h : i < 73742 then
                    checkRangeFast_sound clean01_vext_chk_337 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_338 (by omega) (by omega)
              else
                if h : i < 74917 then
                  if h : i < 74395 then
                    checkRangeFast_sound clean01_vext_chk_339 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_340 (by omega) (by omega)
                else
                  if h : i < 75143 then
                    checkRangeFast_sound clean01_vext_chk_341 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_342 (by omega) (by omega)
            else
              if h : i < 76661 then
                if h : i < 75889 then
                  checkRangeFast_sound clean01_vext_chk_343 (by omega) (by omega)
                else
                  if h : i < 76327 then
                    checkRangeFast_sound clean01_vext_chk_344 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_345 (by omega) (by omega)
              else
                if h : i < 77316 then
                  if h : i < 76946 then
                    checkRangeFast_sound clean01_vext_chk_346 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_347 (by omega) (by omega)
                else
                  if h : i < 77746 then
                    checkRangeFast_sound clean01_vext_chk_348 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_349 (by omega) (by omega)
          else
            if h : i < 81420 then
              if h : i < 79512 then
                if h : i < 78624 then
                  checkRangeFast_sound clean01_vext_chk_350 (by omega) (by omega)
                else
                  if h : i < 79058 then
                    checkRangeFast_sound clean01_vext_chk_351 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_352 (by omega) (by omega)
              else
                if h : i < 80406 then
                  if h : i < 80050 then
                    checkRangeFast_sound clean01_vext_chk_353 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_354 (by omega) (by omega)
                else
                  if h : i < 80885 then
                    checkRangeFast_sound clean01_vext_chk_355 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_356 (by omega) (by omega)
            else
              if h : i < 82614 then
                if h : i < 81847 then
                  checkRangeFast_sound clean01_vext_chk_357 (by omega) (by omega)
                else
                  if h : i < 82247 then
                    checkRangeFast_sound clean01_vext_chk_358 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_359 (by omega) (by omega)
              else
                if h : i < 83172 then
                  if h : i < 82893 then
                    checkRangeFast_sound clean01_vext_chk_360 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_361 (by omega) (by omega)
                else
                  if h : i < 83657 then
                    checkRangeFast_sound clean01_vext_chk_362 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_363 (by omega) (by omega)
        else
          if h : i < 90704 then
            if h : i < 87411 then
              if h : i < 85699 then
                if h : i < 84519 then
                  checkRangeFast_sound clean01_vext_chk_364 (by omega) (by omega)
                else
                  if h : i < 85097 then
                    checkRangeFast_sound clean01_vext_chk_365 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_366 (by omega) (by omega)
              else
                if h : i < 86298 then
                  if h : i < 86020 then
                    checkRangeFast_sound clean01_vext_chk_367 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_368 (by omega) (by omega)
                else
                  if h : i < 86993 then
                    checkRangeFast_sound clean01_vext_chk_369 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_370 (by omega) (by omega)
            else
              if h : i < 88769 then
                if h : i < 87785 then
                  checkRangeFast_sound clean01_vext_chk_371 (by omega) (by omega)
                else
                  if h : i < 88426 then
                    checkRangeFast_sound clean01_vext_chk_372 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_373 (by omega) (by omega)
              else
                if h : i < 89663 then
                  if h : i < 89150 then
                    checkRangeFast_sound clean01_vext_chk_374 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_375 (by omega) (by omega)
                else
                  if h : i < 90207 then
                    checkRangeFast_sound clean01_vext_chk_376 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_377 (by omega) (by omega)
          else
            if h : i < 93546 then
              if h : i < 91991 then
                if h : i < 91133 then
                  checkRangeFast_sound clean01_vext_chk_378 (by omega) (by omega)
                else
                  if h : i < 91584 then
                    checkRangeFast_sound clean01_vext_chk_379 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_380 (by omega) (by omega)
              else
                if h : i < 92650 then
                  if h : i < 92344 then
                    checkRangeFast_sound clean01_vext_chk_381 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_382 (by omega) (by omega)
                else
                  if h : i < 93130 then
                    checkRangeFast_sound clean01_vext_chk_383 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_384 (by omega) (by omega)
            else
              if h : i < 94836 then
                if h : i < 93898 then
                  checkRangeFast_sound clean01_vext_chk_385 (by omega) (by omega)
                else
                  if h : i < 94376 then
                    checkRangeFast_sound clean01_vext_chk_386 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_387 (by omega) (by omega)
              else
                if h : i < 95543 then
                  if h : i < 95215 then
                    checkRangeFast_sound clean01_vext_chk_388 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_389 (by omega) (by omega)
                else
                  if h : i < 95861 then
                    checkRangeFast_sound clean01_vext_chk_390 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_391 (by omega) (by omega)
      else
        if h : i < 109313 then
          if h : i < 102708 then
            if h : i < 99977 then
              if h : i < 97903 then
                if h : i < 96735 then
                  checkRangeFast_sound clean01_vext_chk_392 (by omega) (by omega)
                else
                  if h : i < 97131 then
                    checkRangeFast_sound clean01_vext_chk_393 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_394 (by omega) (by omega)
              else
                if h : i < 98815 then
                  if h : i < 98328 then
                    checkRangeFast_sound clean01_vext_chk_395 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_396 (by omega) (by omega)
                else
                  if h : i < 99317 then
                    checkRangeFast_sound clean01_vext_chk_397 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_398 (by omega) (by omega)
            else
              if h : i < 101087 then
                if h : i < 100388 then
                  checkRangeFast_sound clean01_vext_chk_399 (by omega) (by omega)
                else
                  if h : i < 100641 then
                    checkRangeFast_sound clean01_vext_chk_400 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_401 (by omega) (by omega)
              else
                if h : i < 101839 then
                  if h : i < 101540 then
                    checkRangeFast_sound clean01_vext_chk_402 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_403 (by omega) (by omega)
                else
                  if h : i < 102149 then
                    checkRangeFast_sound clean01_vext_chk_404 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_405 (by omega) (by omega)
          else
            if h : i < 105600 then
              if h : i < 103842 then
                if h : i < 103098 then
                  checkRangeFast_sound clean01_vext_chk_406 (by omega) (by omega)
                else
                  if h : i < 103582 then
                    checkRangeFast_sound clean01_vext_chk_407 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_408 (by omega) (by omega)
              else
                if h : i < 104711 then
                  if h : i < 104276 then
                    checkRangeFast_sound clean01_vext_chk_409 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_410 (by omega) (by omega)
                else
                  if h : i < 105049 then
                    checkRangeFast_sound clean01_vext_chk_411 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_412 (by omega) (by omega)
            else
              if h : i < 107600 then
                if h : i < 106239 then
                  checkRangeFast_sound clean01_vext_chk_413 (by omega) (by omega)
                else
                  if h : i < 106920 then
                    checkRangeFast_sound clean01_vext_chk_414 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_415 (by omega) (by omega)
              else
                if h : i < 108611 then
                  if h : i < 108194 then
                    checkRangeFast_sound clean01_vext_chk_416 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_417 (by omega) (by omega)
                else
                  if h : i < 108951 then
                    checkRangeFast_sound clean01_vext_chk_418 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_419 (by omega) (by omega)
        else
          if h : i < 114287 then
            if h : i < 112358 then
              if h : i < 111203 then
                if h : i < 110071 then
                  checkRangeFast_sound clean01_vext_chk_420 (by omega) (by omega)
                else
                  if h : i < 110731 then
                    checkRangeFast_sound clean01_vext_chk_421 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_422 (by omega) (by omega)
              else
                if h : i < 111731 then
                  if h : i < 111460 then
                    checkRangeFast_sound clean01_vext_chk_423 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_424 (by omega) (by omega)
                else
                  if h : i < 112057 then
                    checkRangeFast_sound clean01_vext_chk_425 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_426 (by omega) (by omega)
            else
              if h : i < 113092 then
                if h : i < 112695 then
                  checkRangeFast_sound clean01_vext_chk_427 (by omega) (by omega)
                else
                  if h : i < 112850 then
                    checkRangeFast_sound clean01_vext_chk_428 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_429 (by omega) (by omega)
              else
                if h : i < 113708 then
                  if h : i < 113391 then
                    checkRangeFast_sound clean01_vext_chk_430 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_431 (by omega) (by omega)
                else
                  if h : i < 113978 then
                    checkRangeFast_sound clean01_vext_chk_432 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_433 (by omega) (by omega)
          else
            if h : i < 119249 then
              if h : i < 115900 then
                if h : i < 114634 then
                  checkRangeFast_sound clean01_vext_chk_434 (by omega) (by omega)
                else
                  if h : i < 115075 then
                    checkRangeFast_sound clean01_vext_chk_435 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_436 (by omega) (by omega)
              else
                if h : i < 117615 then
                  if h : i < 116759 then
                    checkRangeFast_sound clean01_vext_chk_437 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_438 (by omega) (by omega)
                else
                  if h : i < 118311 then
                    checkRangeFast_sound clean01_vext_chk_439 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_440 (by omega) (by omega)
            else
              if h : i < 120548 then
                if h : i < 119730 then
                  checkRangeFast_sound clean01_vext_chk_441 (by omega) (by omega)
                else
                  if h : i < 120104 then
                    checkRangeFast_sound clean01_vext_chk_442 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_443 (by omega) (by omega)
              else
                if h : i < 121361 then
                  if h : i < 120935 then
                    checkRangeFast_sound clean01_vext_chk_444 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_445 (by omega) (by omega)
                else
                  if h : i < 121889 then
                    checkRangeFast_sound clean01_vext_chk_446 (by omega) (by omega)
                  else
                    checkRangeFast_sound clean01_vext_chk_447 (by omega) (by omega)

private theorem clean01_init_all : ∀ i < 256, (clean01_checkInitOne) i = true := fun i hi =>
  if h : i < 130 then
    if h : i < 60 then
      if h : i < 30 then
        if h : i < 10 then
          checkRangeFast_sound clean01_init_chk_0 (by omega) (by omega)
        else
          if h : i < 20 then
            checkRangeFast_sound clean01_init_chk_1 (by omega) (by omega)
          else
            checkRangeFast_sound clean01_init_chk_2 (by omega) (by omega)
      else
        if h : i < 40 then
          checkRangeFast_sound clean01_init_chk_3 (by omega) (by omega)
        else
          if h : i < 50 then
            checkRangeFast_sound clean01_init_chk_4 (by omega) (by omega)
          else
            checkRangeFast_sound clean01_init_chk_5 (by omega) (by omega)
    else
      if h : i < 90 then
        if h : i < 70 then
          checkRangeFast_sound clean01_init_chk_6 (by omega) (by omega)
        else
          if h : i < 80 then
            checkRangeFast_sound clean01_init_chk_7 (by omega) (by omega)
          else
            checkRangeFast_sound clean01_init_chk_8 (by omega) (by omega)
      else
        if h : i < 110 then
          if h : i < 100 then
            checkRangeFast_sound clean01_init_chk_9 (by omega) (by omega)
          else
            checkRangeFast_sound clean01_init_chk_10 (by omega) (by omega)
        else
          if h : i < 120 then
            checkRangeFast_sound clean01_init_chk_11 (by omega) (by omega)
          else
            checkRangeFast_sound clean01_init_chk_12 (by omega) (by omega)
  else
    if h : i < 190 then
      if h : i < 160 then
        if h : i < 140 then
          checkRangeFast_sound clean01_init_chk_13 (by omega) (by omega)
        else
          if h : i < 150 then
            checkRangeFast_sound clean01_init_chk_14 (by omega) (by omega)
          else
            checkRangeFast_sound clean01_init_chk_15 (by omega) (by omega)
      else
        if h : i < 170 then
          checkRangeFast_sound clean01_init_chk_16 (by omega) (by omega)
        else
          if h : i < 180 then
            checkRangeFast_sound clean01_init_chk_17 (by omega) (by omega)
          else
            checkRangeFast_sound clean01_init_chk_18 (by omega) (by omega)
    else
      if h : i < 220 then
        if h : i < 200 then
          checkRangeFast_sound clean01_init_chk_19 (by omega) (by omega)
        else
          if h : i < 210 then
            checkRangeFast_sound clean01_init_chk_20 (by omega) (by omega)
          else
            checkRangeFast_sound clean01_init_chk_21 (by omega) (by omega)
      else
        if h : i < 238 then
          if h : i < 229 then
            checkRangeFast_sound clean01_init_chk_22 (by omega) (by omega)
          else
            checkRangeFast_sound clean01_init_chk_23 (by omega) (by omega)
        else
          if h : i < 247 then
            checkRangeFast_sound clean01_init_chk_24 (by omega) (by omega)
          else
            checkRangeFast_sound clean01_init_chk_25 (by omega) (by omega)

private theorem clean01_edge_all : ∀ i < 4534, (clean01_checkEdgeOne) i = true := fun i hi =>
  if h : i < 2240 then
    if h : i < 1120 then
      if h : i < 560 then
        if h : i < 240 then
          if h : i < 80 then
            checkRangeFast_sound clean01_edge_chk_0 (by omega) (by omega)
          else
            if h : i < 160 then
              checkRangeFast_sound clean01_edge_chk_1 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_2 (by omega) (by omega)
        else
          if h : i < 400 then
            if h : i < 320 then
              checkRangeFast_sound clean01_edge_chk_3 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_4 (by omega) (by omega)
          else
            if h : i < 480 then
              checkRangeFast_sound clean01_edge_chk_5 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_6 (by omega) (by omega)
      else
        if h : i < 800 then
          if h : i < 640 then
            checkRangeFast_sound clean01_edge_chk_7 (by omega) (by omega)
          else
            if h : i < 720 then
              checkRangeFast_sound clean01_edge_chk_8 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_9 (by omega) (by omega)
        else
          if h : i < 960 then
            if h : i < 880 then
              checkRangeFast_sound clean01_edge_chk_10 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_11 (by omega) (by omega)
          else
            if h : i < 1040 then
              checkRangeFast_sound clean01_edge_chk_12 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_13 (by omega) (by omega)
    else
      if h : i < 1680 then
        if h : i < 1360 then
          if h : i < 1200 then
            checkRangeFast_sound clean01_edge_chk_14 (by omega) (by omega)
          else
            if h : i < 1280 then
              checkRangeFast_sound clean01_edge_chk_15 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_16 (by omega) (by omega)
        else
          if h : i < 1520 then
            if h : i < 1440 then
              checkRangeFast_sound clean01_edge_chk_17 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_18 (by omega) (by omega)
          else
            if h : i < 1600 then
              checkRangeFast_sound clean01_edge_chk_19 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_20 (by omega) (by omega)
      else
        if h : i < 1920 then
          if h : i < 1760 then
            checkRangeFast_sound clean01_edge_chk_21 (by omega) (by omega)
          else
            if h : i < 1840 then
              checkRangeFast_sound clean01_edge_chk_22 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_23 (by omega) (by omega)
        else
          if h : i < 2080 then
            if h : i < 2000 then
              checkRangeFast_sound clean01_edge_chk_24 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_25 (by omega) (by omega)
          else
            if h : i < 2160 then
              checkRangeFast_sound clean01_edge_chk_26 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_27 (by omega) (by omega)
  else
    if h : i < 3349 then
      if h : i < 2796 then
        if h : i < 2480 then
          if h : i < 2320 then
            checkRangeFast_sound clean01_edge_chk_28 (by omega) (by omega)
          else
            if h : i < 2400 then
              checkRangeFast_sound clean01_edge_chk_29 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_30 (by omega) (by omega)
        else
          if h : i < 2638 then
            if h : i < 2559 then
              checkRangeFast_sound clean01_edge_chk_31 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_32 (by omega) (by omega)
          else
            if h : i < 2717 then
              checkRangeFast_sound clean01_edge_chk_33 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_34 (by omega) (by omega)
      else
        if h : i < 3033 then
          if h : i < 2875 then
            checkRangeFast_sound clean01_edge_chk_35 (by omega) (by omega)
          else
            if h : i < 2954 then
              checkRangeFast_sound clean01_edge_chk_36 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_37 (by omega) (by omega)
        else
          if h : i < 3191 then
            if h : i < 3112 then
              checkRangeFast_sound clean01_edge_chk_38 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_39 (by omega) (by omega)
          else
            if h : i < 3270 then
              checkRangeFast_sound clean01_edge_chk_40 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_41 (by omega) (by omega)
    else
      if h : i < 3902 then
        if h : i < 3586 then
          if h : i < 3428 then
            checkRangeFast_sound clean01_edge_chk_42 (by omega) (by omega)
          else
            if h : i < 3507 then
              checkRangeFast_sound clean01_edge_chk_43 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_44 (by omega) (by omega)
        else
          if h : i < 3744 then
            if h : i < 3665 then
              checkRangeFast_sound clean01_edge_chk_45 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_46 (by omega) (by omega)
          else
            if h : i < 3823 then
              checkRangeFast_sound clean01_edge_chk_47 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_48 (by omega) (by omega)
      else
        if h : i < 4218 then
          if h : i < 4060 then
            if h : i < 3981 then
              checkRangeFast_sound clean01_edge_chk_49 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_50 (by omega) (by omega)
          else
            if h : i < 4139 then
              checkRangeFast_sound clean01_edge_chk_51 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_52 (by omega) (by omega)
        else
          if h : i < 4376 then
            if h : i < 4297 then
              checkRangeFast_sound clean01_edge_chk_53 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_54 (by omega) (by omega)
          else
            if h : i < 4455 then
              checkRangeFast_sound clean01_edge_chk_55 (by omega) (by omega)
            else
              checkRangeFast_sound clean01_edge_chk_56 (by omega) (by omega)

theorem clean01_closedOK (iid : Nat) : (clean01_table iid).closedOK = true := by
  unfold clean01_table clean01_nodePool
  apply mkFixTableV2_closedOK clean01_vecs0 clean01_pools0 clean01_stbl_all clean01_vst_all clean01_pe_all
  intro g1 hg1
  have hc : clean01_clusterOf iid < clean01_K := Nat.mod_lt _ (by decide)
  have hidx : clean01_clusterOf iid * clean01_NG + g1 < clean01_K * clean01_NG := by
    have h1 : (clean01_clusterOf iid + 1) * clean01_NG ≤ clean01_K * clean01_NG := Nat.mul_le_mul_right clean01_NG hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hn := clean01_node_all (clean01_clusterOf iid * clean01_NG + g1) hidx
  unfold clean01_checkNodeAll at hn
  have hdiv : (clean01_clusterOf iid * clean01_NG + g1) / clean01_NG = clean01_clusterOf iid := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < clean01_NG), Nat.div_eq_of_lt hg1, Nat.add_zero]
  have hmod : (clean01_clusterOf iid * clean01_NG + g1) % clean01_NG = g1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg1]
  simpa only [hdiv, hmod] using hn

private lemma clean01_code_inj {k1 k2 : Nat} {s1 s2 : FrozenState} {p1 p2 o1 o2 : Bool}
    (hk1 : k1 ≤ 23) (hk2 : k2 ≤ 23)
    (hpp1 : s1.prevPrev ≠ .st3) (hpp2 : s2.prevPrev ≠ .st3)
    (hp1 : s1.prev ≠ .st3) (hp2 : s2.prev ≠ .st3)
    (hrc1 : s1.rClosed ≤ 1) (hrc2 : s2.rClosed ≤ 1)
    (hrt1 : s1.rTele = 0) (hrt2 : s2.rTele = 0)
    (hh61 : s1.has60 = false) (hh62 : s2.has60 = false)
    (hag1 : -1 ≤ s1.age ∧ s1.age ≤ 2) (hag2 : -1 ≤ s2.age ∧ s2.age ≤ 2)
    (hp1_ok : p1 = true → s1.rClosed = 1) (hp2_ok : p2 = true → s2.rClosed = 1)
    (ho1_ok : o1 = true → k1 ≤ 13 ∧ p1 = true ∧ s1.rClosed = 1)
    (ho2_ok : o2 = true → k2 ≤ 13 ∧ p2 = true ∧ s2.rClosed = 1)
    (heq : clean01_stateCode k1 s1 p1 o1 = clean01_stateCode k2 s2 p2 o2) :
    k1 = k2 ∧ s1 = s2 ∧ p1 = p2 ∧ o1 = o2 := by
  rcases s1 with ⟨pp1, q1, m1, rn1, rc1, rt1, h61, lb1, ox1, ag1, ar1⟩
  rcases s2 with ⟨pp2, q2, m2, rn2, rc2, rt2, h62, lb2, ox2, ag2, ar2⟩
  simp only at hpp1 hpp2 hp1 hp2 hrc1 hrc2 hrt1 hrt2 hh61 hh62 hag1 hag2 hp1_ok hp2_ok ho1_ok ho2_ok
  subst hrt1 hrt2 hh61 hh62
  unfold clean01_stateCode at heq; dsimp only at heq
  have hpp1_lt : colIdx6 pp1 < 5 := by cases pp1 <;> simp_all [colIdx6]
  have hpp2_lt : colIdx6 pp2 < 5 := by cases pp2 <;> simp_all [colIdx6]
  have hp1_lt : colIdx6 q1 < 5 := by cases q1 <;> simp_all [colIdx6]
  have hp2_lt : colIdx6 q2 < 5 := by cases q2 <;> simp_all [colIdx6]
  have hox1 := ox1.isLt; have hox2 := ox2.isLt
  have har1 := ar1.isLt; have har2 := ar2.isLt
  have ha1 : (min ag1 2 + 1).toNat < 4 := by omega
  have ha2 : (min ag2 2 + 1).toNat < 4 := by omega
  have hax1 : clean01_aux k1 rc1 p1 o1 < 4 := by unfold clean01_aux; split_ifs <;> omega
  have hax2 : clean01_aux k2 rc2 p2 o2 < 4 := by unfold clean01_aux; split_ifs <;> omega
  set bm1 := if m1 = true then 1 else 0; set bm2 := if m2 = true then 1 else 0
  set br1 := if rn1 = true then 1 else 0; set br2 := if rn2 = true then 1 else 0
  set bl1 := if lb1 = true then 1 else 0; set bl2 := if lb2 = true then 1 else 0
  have hbm1 : bm1 < 2 := by dsimp [bm1]; split_ifs <;> omega
  have hbm2 : bm2 < 2 := by dsimp [bm2]; split_ifs <;> omega
  have hbr1 : br1 < 2 := by dsimp [br1]; split_ifs <;> omega
  have hbr2 : br2 < 2 := by dsimp [br2]; split_ifs <;> omega
  have hbl1 : bl1 < 2 := by dsimp [bl1]; split_ifs <;> omega
  have hbl2 : bl2 < 2 := by dsimp [bl2]; split_ifs <;> omega
  have hk : k1 = k2 := by omega
  have hpp_i : colIdx6 pp1 = colIdx6 pp2 := by omega
  have hp_i : colIdx6 q1 = colIdx6 q2 := by omega
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hbl : bl1 = bl2 := by omega
  have hox : ox1.val = ox2.val := by omega
  have hba : (min ag1 2 + 1).toNat = (min ag2 2 + 1).toNat := by omega
  have har : ar1.val = ar2.val := by omega
  have hax : clean01_aux k1 rc1 p1 o1 = clean01_aux k2 rc2 p2 o2 := by omega
  have hpp_eq := colIdx6_inj hpp_i; have hp_eq := colIdx6_inj hp_i
  have hm_eq : m1 = m2 := by cases m1 <;> cases m2 <;> simp_all [bm1, bm2]
  have hrn_eq : rn1 = rn2 := by cases rn1 <;> cases rn2 <;> simp_all [br1, br2]
  have hlb_eq : lb1 = lb2 := by cases lb1 <;> cases lb2 <;> simp_all [bl1, bl2]
  have hox_eq : ox1 = ox2 := Fin.ext hox
  have hag_eq : ag1 = ag2 := by omega
  have har_eq : ar1 = ar2 := Fin.ext har
  subst hk
  have hrc_eq : rc1 = rc2 := by unfold clean01_aux at hax; simp only [beq_iff_eq] at hax; split_ifs at hax <;> omega
  subst hrc_eq
  have hp2_eq : p1 = p2 := by
    cases p1 <;> cases p2
    · rfl
    · have hr1 := hp2_ok rfl; unfold clean01_aux at hax; split_ifs at hax <;> simp_all
    · have hr1 := hp1_ok rfl; unfold clean01_aux at hax; split_ifs at hax <;> simp_all
    · rfl
  subst hp2_eq
  have ho_eq : o1 = o2 := by
    cases o1 <;> cases o2
    · rfl
    · have ⟨h13, hp, hr1⟩ := ho2_ok rfl; unfold clean01_aux at hax; split_ifs at hax <;> simp_all
    · have ⟨h13, hp, hr1⟩ := ho1_ok rfl; unfold clean01_aux at hax; split_ifs at hax <;> simp_all
    · rfl
  subst hpp_eq hp_eq hm_eq hrn_eq hlb_eq hox_eq hag_eq har_eq ho_eq
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem clean01_decode_state {k : Nat} {s : FrozenState} {p2 o12 : Bool}
    (hlt : clean01_gidOf k s p2 o12 < clean01_NG)
    (hk : k ≤ 23) (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age) :
    let g := clean01_gidOf k s p2 o12
    k = clean01_gK.get g ∧ capAge s = clean01_gFS.get g ∧
    (decide (s.rClosed = 1) && p2) = clean01_gP2.get g ∧
    (decide (k ≤ 13) && decide (s.rClosed = 1) && p2 && o12) = clean01_gOk12.get g := by
  unfold clean01_gidOf at hlt
  by_cases h3 : (s.prevPrev == .st3 || s.prev == .st3) = true
  · simp [h3] at hlt
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hlt
    have hpp : s.prevPrev ≠ .st3 := by intro h; exact h3 (by simp [h])
    have hq : s.prev ≠ .st3 := by intro h; exact h3 (by simp [h])
    set g := bsearchT16_24 clean01_gCode clean01_NG (clean01_stateCode k s p2 o12)
    have hg_eq : clean01_gidOf k s p2 o12 = g := by unfold clean01_gidOf; simp [h3, g]
    dsimp only; rw [hg_eq]
    have hcode_eq := bsearchT16_24_sound hlt
    have hmeta := clean01_gMeta_all g hlt; unfold clean01_checkGMetaOne at hmeta
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne, ne_eq, beq_iff_eq] at hmeta
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk', hpp'⟩, hp'⟩, hrc'⟩, hrt'⟩, hh6'⟩, haglo'⟩, haghi'⟩, hp2'⟩, ho12'⟩, hceq'⟩ := hmeta
    set p2e := decide (s.rClosed = 1) && p2
    set o12e := decide (k ≤ 13) && decide (s.rClosed = 1) && p2 && o12
    have hcd : clean01_stateCode k (capAge s) p2e o12e =
        clean01_stateCode (clean01_gK.get g) (clean01_gFS.get g) (clean01_gP2.get g) (clean01_gOk12.get g) := by
      rw [hceq', hcode_eq]; unfold clean01_stateCode capAge; dsimp only
      have hmin : min (min s.age 2) 2 = min s.age 2 := by omega
      have hax : clean01_aux k s.rClosed p2e o12e = clean01_aux k s.rClosed p2 o12 := by
        unfold clean01_aux; dsimp only [p2e, o12e]
        by_cases hr0 : s.rClosed = 0
        · simp [hr0]
        · have hr1 : s.rClosed = 1 := by omega
          cases p2 <;> cases o12 <;> by_cases h13 : k ≤ 13 <;> simp [hr0, hr1, h13]
      rw [hmin, hax]
    exact clean01_code_inj hk hk' hpp hpp' hq hp' hrc hrc' hrt hrt' hh6 hh6'
      (by unfold capAge; dsimp; omega) ⟨haglo', haghi'⟩
      (fun h => by simp only [p2e, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1)
      (fun h => by rcases hp2' with hc | hok; exact absurd h (by simp [hc]); exact hok)
      (fun h => by simp only [o12e, p2e, Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact ⟨h.1.1.1, ⟨h.1.1.2, h.1.2⟩, h.1.1.2⟩)
      (fun h => by rcases ho12' with hc | hok; exact absurd h (by simp [hc]); exact ⟨hok.1.1, hok.1.2, hok.2⟩) hcd

theorem clean01_step_mem {iid k : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch} {p2 o12 : Bool}
    (hlt : clean01_gidOf k s p2 o12 < clean01_NG) (hk : k < 23) (hc : c ≠ .st3)
    (hrc : s.rClosed ≤ 1) (hrt : s.rTele = 0) (hh6 : s.has60 = false) (hag : -1 ≤ s.age)
    (htr : (b, s') ∈ frozenTransitions 1 s (k + 2) c) :
    let p2' := clean01_nextP2 s s' c b p2
    let o12' := clean01_nextOk12 k s s' c b o12
    clean01_gidOf (k + 1) s' p2' o12' < clean01_NG ∧
    (s'.rClosed ≤ 1 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ -1 ≤ s'.age) ∧
    (clean01_gidOf k s p2 o12, clean01_gidOf (k + 1) s' p2' o12', b.params s c) ∈ (clean01_table iid).edges := by
  obtain ⟨hk_eq, hs_eq, hp2_eq, ho12_eq⟩ := clean01_decode_state hlt (by omega) hrc hrt hh6 hag
  set g := clean01_gidOf k s p2 o12
  have hinv' : s'.rClosed ≤ 1 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ -1 ≤ s'.age := by
    have hage' := frozenTransitions_age_ge_neg1 hag htr
    unfold frozenTransitions at htr; split_ifs at htr
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at htr
      obtain ⟨b0, ⟨_, hbud0⟩, hpair⟩ := htr
      have hs' : s' = frozenNormalize 1 (frozenAdvance s (k + 2) c b0) := (Prod.mk.inj hpair).2.symm
      have hc1 := frozenNormalize_cap1_counters hbud0
      rw [hs']; exact ⟨hc1.2.2, hc1.1, hc1.2.1, hs' ▸ hage'⟩
    · simp at htr
  obtain ⟨b', s'', htr_ca, hpar_eq, hbud_eq, hca_eq⟩ := frozenTransitions_capAge_lift htr
  have htr' : (b', s'') ∈ frozenTransitions 1 (clean01_gFS.get g) (clean01_gK.get g + 2) c := by rw [← hk_eq, ← hs_eq]; exact htr_ca
  have hgt := clean01_gTrans_all g hlt; unfold clean01_checkGTransOne at hgt
  simp only [show ¬ 23 ≤ clean01_gK.get g by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hgt
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hgt c (mem_allCols5 hc)) (b', s'') htr'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have htot'' : s''.total = s'.total := by have := congrArg FrozenState.total hca_eq; simpa only [capAge_total] using this
  have hgid_eq : clean01_gidOf (k + 1) s' (clean01_nextP2 s s' c b p2) (clean01_nextOk12 k s s' c b o12) =
      clean01_gidOf (clean01_gK.get g + 1) s''
        (clean01_nextP2 (clean01_gFS.get g) s'' c b' (clean01_gP2.get g))
        (clean01_nextOk12 (clean01_gK.get g) (clean01_gFS.get g) s'' c b' (clean01_gOk12.get g)) := by
    rw [← hk_eq]; unfold clean01_gidOf clean01_stateCode
    have hpp' : s''.prevPrev = s'.prevPrev := by simpa [capAge] using congrArg FrozenState.prevPrev hca_eq
    have hp' : s''.prev = s'.prev := by simpa [capAge] using congrArg FrozenState.prev hca_eq
    rw [hpp', hp']
    by_cases h3 : (s'.prevPrev == .st3 || s'.prev == .st3) = true
    · simp [h3]
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]; congr 1
      have hrc' : s''.rClosed = s'.rClosed := by simpa [capAge] using congrArg FrozenState.rClosed hca_eq
      have hm' : s''.merged = s'.merged := by simpa [capAge] using congrArg FrozenState.merged hca_eq
      have hrn' : s''.reqNext = s'.reqNext := by simpa [capAge] using congrArg FrozenState.reqNext hca_eq
      have hlb' : s''.leftBusy = s'.leftBusy := by simpa [capAge] using congrArg FrozenState.leftBusy hca_eq
      have hox' : s''.inOneX = s'.inOneX := by simpa [capAge] using congrArg FrozenState.inOneX hca_eq
      have hag' : min s''.age 2 = min s'.age 2 := by simpa [capAge] using congrArg FrozenState.age hca_eq
      have har' : s''.atR = s'.atR := by simpa [capAge] using congrArg FrozenState.atR hca_eq
      have hp2_e : clean01_nextP2 (clean01_gFS.get g) s'' c b' (clean01_gP2.get g) = clean01_nextP2 s s' c b p2 := by
        rw [← hs_eq, ← hp2_eq]; unfold clean01_nextP2; rw [capAge_total, htot'', hbud_eq]
        simp only [capAge]; split_ifs with h0 h01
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
      have ho12_e : clean01_aux (k + 1) s'.rClosed (clean01_nextP2 s s' c b p2)
          (clean01_nextOk12 k (clean01_gFS.get g) s'' c b' (clean01_gOk12.get g)) =
          clean01_aux (k + 1) s'.rClosed (clean01_nextP2 s s' c b p2) (clean01_nextOk12 k s s' c b o12) := by
        rw [← hs_eq, ← ho12_eq]; unfold clean01_nextOk12; rw [capAge_total, htot'', hbud_eq]
        simp only [capAge]; split_ifs with h0 h01
        · rfl
        · rfl
        · have hst' : s'.total = 1 := by
            have hle' : s'.total ≤ 1 := by unfold FrozenState.total runDefect; simp [hinv'.2.1, hinv'.2.2.1]; omega
            have hne0' : s'.total ≠ 0 := by intro hz; exact h0 (by simp [hz])
            omega
          have hrc1 : s.rClosed = 1 := by
            have hne : s.total ≠ 0 := by intro hz; exact h01 (by simp [hz, hst'])
            unfold FrozenState.total runDefect at hne; simp [hrt, hh6] at hne; omega
          unfold clean01_aux
          by_cases hr0 : (s'.rClosed == 0) = true
          · simp [hr0]
          · by_cases hnp : (!clean01_nextP2 s s' c b p2) = true
            · simp [hr0, hnp]
            · have hp2t : p2 = true := by
                have : clean01_nextP2 s s' c b p2 = p2 := by unfold clean01_nextP2; simp [h0, h01]
                cases p2 <;> simp_all
              have hcond : (decide (k + 1 ≤ 13) && (decide (k ≤ 13) && decide (s.rClosed = 1) && p2 && o12)) =
                  (decide (k + 1 ≤ 13) && o12) := by
                by_cases hk13 : k + 1 ≤ 13
                · simp [hk13, show k ≤ 13 by omega, hrc1, hp2t]
                · simp [hk13]
              simp only [hr0, hnp, Bool.false_eq_true, ↓reduceIte, hcond]
      rw [hrc', hm', hrn', hlb', hox', hag', har', hp2_e, ho12_e]
  dsimp only; rw [hgid_eq]; refine ⟨h1.1, hinv', ?_⟩
  obtain ⟨e, he_mem, he_ok⟩ := List.any_eq_true.mp h1.2
  simp only [Bool.and_eq_true, beq_iff_eq] at he_ok
  have hpar_g : clean01_rcps.get e.2 = b.params s c := by rw [he_ok.2, ← hs_eq]; exact hpar_eq
  rw [← he_ok.1, ← hpar_g]; exact mkFixTableV2_mem_edges hlt he_mem

private lemma clean01_extByVExt_sound {kind p1 pout : Nat} {hRm1 hRm hLm merged : Bool}
    (hk : kind ≤ 4) (hpout : pout < clean01_NoutMax)
    (hcov : checkPoolExtByVExt clean01_Mv clean01_pools clean01_vExt (clean01_specId kind hRm1 hRm hLm merged) p1 pout = true) :
    (kind = 0 → poolLeBool DP13.leBool (poolGetStd13 pout)
        (poolExtractRunToFrontier true hRm1 hRm hLm merged false false 0 (decodePoolI clean01_stMap clean01_vecs (clean01_pools.get p1))) = true) ∧
    (kind = 1 → poolLeBool DP13.leBool (poolGetStd13 pout)
        (poolExtractRunToFrontier true hRm1 hRm hLm merged false true 0 (decodePoolI clean01_stMap clean01_vecs (clean01_pools.get p1))) = true) ∧
    (kind = 2 → poolLeBool DP13.leBool (poolGetStd13 pout)
        (poolExtractRunToM1In true hRm1 hRm hLm merged false (decodePoolI clean01_stMap clean01_vecs (clean01_pools.get p1))) = true) ∧
    (kind = 3 → poolLeBool DP13.leBool (poolGetStd13 pout)
        (DPEval.poolStepPlain13 0 true true false
          (poolExtractRunToFrontier true hRm1 hRm hLm merged false false 1 (decodePoolI clean01_stMap clean01_vecs (clean01_pools.get p1)))) = true) ∧
    (kind = 4 → poolLeBool DP13.leBool (poolGetStd13 pout)
        (DPEval.poolStepPlain13 0 false true false
          (poolExtractRunToFrontier true hRm1 hRm hLm merged false false 1 (decodePoolI clean01_stMap clean01_vecs (clean01_pools.get p1)))) = true) := by
  have hpout_ok := clean01_outPool_all pout hpout
  unfold clean01_checkOutPoolOne at hpout_ok
  set sp := clean01_specId kind hRm1 hRm hLm merged
  have hsp_all : ∀ k ≤ 4, ∀ b0 b1 b2 b3 : Bool,
      let sp' := (((k * 2 + (if b0 then 1 else 0)) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)
      sp' < 80 ∧ (sp' % 2 == 1) = b3 ∧ ((sp' / 2) % 2 == 1) = b2 ∧ (((sp' / 2) / 2) % 2 == 1) = b1 ∧
      ((((sp' / 2) / 2) / 2) % 2 == 1) = b0 ∧ ((((sp' / 2) / 2) / 2) / 2) = k := by
    intro k hk' b0 b1 b2 b3
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  obtain ⟨hsp_lt, h3, h2, h1, h0, hkd⟩ := hsp_all kind hk hRm1 hRm hLm merged
  have hrow := clean01_exttbl_all sp hsp_lt
  unfold clean01_checkExtTblRow at hrow; dsimp only at hrow
  have h3' : (sp % 2 == 1) = merged := h3
  have h2' : ((sp / 2) % 2 == 1) = hLm := h2
  have h1' : (((sp / 2) / 2) % 2 == 1) = hRm := h1
  have h0' : ((((sp / 2) / 2) / 2) % 2 == 1) = hRm1 := h0
  have hkd' : ((((sp / 2) / 2) / 2) / 2) = kind := hkd
  rw [h3', h2', h1', h0', hkd'] at hrow
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; exact poolExtFrontierByVExt_sound hpout_ok clean01_vext_all hcov hrow
  · subst h; exact poolExtFrontierByVExt_sound hpout_ok clean01_vext_all hcov hrow
  · subst h; exact poolExtM1InByVExt_sound hpout_ok clean01_vext_all hcov hrow
  · subst h; exact poolExtEndDefectByVExt_sound hpout_ok clean01_vext_all hcov hrow
  · subst h; exact poolExtEndDefectByVExt_sound hpout_ok clean01_vext_all hcov hrow

theorem clean01_init_std {iid : Nat} (hiid : iid < clean01_Ninp)
    {P13 : List DP13} {tL_in : Bool} (hpin : poolGet (clean01_inpPin.get iid) = (.std P13, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let g0 := clean01_gidOf 0 (frozenInit c1) false false
    g0 < clean01_NG ∧
    poolLeBool DP10.leBool ((clean01_table iid).poolAt g0)
      (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt
        (poolPrepNonM1 tL_in true (clean01_inpFirst.get iid) (clean01_inpEm.get iid) P13)) = true := by
  have hc := clean01_init_all iid hiid; unfold clean01_checkInitOne at hc
  have hmem_c1 : c1 ∈ ([V10ColState.st2, .st1R, .st1X, .st0] : List V10ColState) := by cases c1 <;> simp_all
  have h1c := List.all_eq_true.mp hc c1 hmem_c1; rw [Bool.and_eq_true, decide_eq_true_eq] at h1c
  refine ⟨h1c.1, ?_⟩; rw [clean01_table, mkFixTableV2_poolAt h1c.1]
  have h2 := h1c.2
  by_cases hp0 : clean01_nodePool iid (clean01_gidOf 0 (frozenInit c1) false false) = 0
  · rw [hp0, clean01_pools0]; exact poolLeBool_sink_poolI clean01_vecs0 _
  · have hne0 : (clean01_nodePool iid (clean01_gidOf 0 (frozenInit c1) false false) == 0) = false := beq_false_of_ne hp0
    dsimp only at h2; rw [hne0] at h2; simp only [Bool.false_eq_true, ↓reduceIte, hpin] at h2
    unfold poolPrepNonM1; dsimp only
    have hext0 : (if (!clean01_inpFirst.get iid && !tL_in && !true) = true then 1 else 0) = 0 := by simp
    simp only [hext0, beq_self_eq_true, ↓reduceIte]
    cases hcl : (!clean01_inpFirst.get iid && clean01_inpEm.get iid != 1)
    · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier
      apply poolLeBool_paretoMap_fast_dp10; rw [List.all_eq_true]; intro d hd
      obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 d hd)
      rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI clean01_stMap (clean01_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, hle⟩
    · simp only [hcl, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier poolCloseS13
      apply poolLeBool_paretoMap2_fast; rw [List.all_eq_true]; intro d hd
      obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 d hd)
      rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI clean01_stMap (clean01_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, hle⟩

theorem clean01_init_m1 {iid : Nat} (hiid : iid < clean01_Ninp)
    {P14 : List DP14} {tL_in : Bool} (hpin : poolGet (clean01_inpPin.get iid) = (.m1 P14, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let g0 := clean01_gidOf 0 (frozenInit c1) false false
    g0 < clean01_NG ∧
    poolLeBool DP10.leBool ((clean01_table iid).poolAt g0)
      (poolInitRunFromM1 (decide (clean01_inpEm.get iid = 2)) c1.hasL (decide (c1 = .st2))
        c1.qExt (if c1 = .st2 then 1 else 2) P14) = true := by
  have hc := clean01_init_all iid hiid; unfold clean01_checkInitOne at hc
  have hmem_c1 : c1 ∈ ([V10ColState.st2, .st1R, .st1X, .st0] : List V10ColState) := by cases c1 <;> simp_all
  have h1c := List.all_eq_true.mp hc c1 hmem_c1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1c
  refine ⟨h1c.1, ?_⟩; rw [clean01_table, mkFixTableV2_poolAt h1c.1]
  have h2 := h1c.2
  by_cases hp0 : clean01_nodePool iid (clean01_gidOf 0 (frozenInit c1) false false) = 0
  · rw [hp0, clean01_pools0]; exact poolLeBool_sink_poolI clean01_vecs0 _
  · simp only [hp0, beq_iff_eq, ↓reduceIte, hpin] at h2
    unfold poolInitRunFromM1; apply poolLeBool_paretoMap_fast_dp10
    rw [List.all_eq_true]; intro d hd
    obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 d hd)
    rw [List.any_eq_true]; unfold decodePoolI
    refine ⟨decodeVecI clean01_stMap (clean01_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, ?_⟩
    cases c1 <;> simpa using hle

theorem clean01_edge_multi_sound {eid : Nat} (heid : eid < 4534)
    {pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hmulti : clean01_isMultiCid cid = true) :
    let iid := clean01_edgeIid.get eid
    iid < clean01_Ninp ∧ clean01_inpPin.get iid = pid_in ∧ clean01_inpEm.get iid = em_in ∧
    clean01_inpFirst.get iid = is_first ∧
    (∃ A : List DP13, poolGet pid_out = (.std A, !clean01_isMnteCid cid)) ∧
    (if clean01_isH01Cid cid then em_out ≤ 2 else em_out = 0) ∧
    ∀ g ∈ clean01_tgtNodes.get cid, g < clean01_NG →
      let s := clean01_gFS.get g
      match clean01_cidKind cid em_out with
      | 0 => poolLeBool DP13.leBool (poolGetStd13 pid_out)
          (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0 ((clean01_table iid).poolAt g)) = true
      | 1 => poolLeBool DP13.leBool (poolGetStd13 pid_out)
          (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false true 0 ((clean01_table iid).poolAt g)) = true
      | 2 => poolLeBool DP13.leBool (poolGetStd13 pid_out)
          (poolExtractRunToM1In true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false ((clean01_table iid).poolAt g)) = true
      | 3 => poolLeBool DP13.leBool (poolGetStd13 pid_out)
          (DPEval.poolStepPlain13 0 true true false
            (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 1 ((clean01_table iid).poolAt g))) = true
      | _ => poolLeBool DP13.leBool (poolGetStd13 pid_out)
          (DPEval.poolStepPlain13 0 false true false
            (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 1 ((clean01_table iid).poolAt g))) = true := by
  have hc := clean01_edge_all eid heid; unfold clean01_checkEdgeOne at hc; rw [he] at hc; dsimp only at hc
  unfold clean01_isMultiCid at hmulti
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hmulti
  have hor : (clean01_isH01Cid cid || clean01_isM5eCid cid || clean01_isMnteCid cid) = true := hmulti.1
  have hne121 : (cid == 121 || cid == 130) = false := by simp [hmulti.2.1, hmulti.2.2]
  simp only [hor, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  cases hpo : poolGet pid_out with
  | mk jp tLo =>
    cases jp with
    | m1 _ => rw [hpo] at hc; cases hc
    | std A =>
      rw [hpo] at hc
      by_cases htlo : (tLo != !clean01_isMnteCid cid) = true
      · simp [htlo] at hc
      · simp only [htlo, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        have htlo_eq : tLo = !clean01_isMnteCid cid := by clear * - htlo; cases tLo <;> cases h : clean01_isMnteCid cid <;> simp_all
        have hM := hc.2; simp only [hne121, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hM
        obtain ⟨⟨⟨⟨⟨⟨hiid_lt, hpout_lt⟩, hpin_eq⟩, hemi_eq⟩, hisf_eq⟩, hem_ok⟩, hall_g⟩ := hM
        refine ⟨hiid_lt, hpin_eq, hemi_eq, hisf_eq, ⟨A, by rw [htlo_eq]⟩, ?_, ?_⟩
        · split_ifs at hem_ok ⊢ <;> simp_all
        · intro g hg hg_lt
          have h1 := List.all_eq_true.mp hall_g g hg
          have hkind_le : clean01_cidKind cid em_out ≤ 4 := by unfold clean01_cidKind; split_ifs <;> omega
          have hres := clean01_extByVExt_sound hkind_le hpout_lt h1
          rw [clean01_table, mkFixTableV2_poolAt hg_lt]
          rcases (by omega : clean01_cidKind cid em_out = 0 ∨ clean01_cidKind cid em_out = 1 ∨ clean01_cidKind cid em_out = 2 ∨ clean01_cidKind cid em_out = 3 ∨ clean01_cidKind cid em_out = 4) with h0 | h1' | h2' | h3' | h4'
          · simp only [h0]; exact hres.1 h0
          · simp only [h1']; exact hres.2.1 h1'
          · simp only [h2']; exact hres.2.2.1 h2'
          · simp only [h3']; exact hres.2.2.2.1 h3'
          · simp only [h4']; exact hres.2.2.2.2 h4'

theorem clean01_edge_d3_std {eid : Nat} (heid : eid < 4534)
    {pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hd3 : clean01_isD3Cid cid = true)
    {P13 : List DP13} {tL_in : Bool} (hpin : poolGet pid_in = (.std P13, tL_in)) :
    em_out = 0 ∧ (em_in ≠ 1 ∨ is_first = true) ∧
    ∃ A : List DP13, poolGet pid_out = (.std A, clean01_isM5eCid cid) ∧
      poolLeBool DP13.leBool A
        (DPEval.poolStepPlain13 0 (clean01_isM5eCid cid) true false
          (DPEval.poolStepPlain13 1 true true false
            (DPEval.poolStepPlain13 0 true tL_in (tL_in && true)
              (poolPrepNonM1 tL_in true is_first em_in P13)))) = true := by
  have hc := clean01_edge_all eid heid; unfold clean01_checkEdgeOne at hc; rw [he] at hc; dsimp only at hc
  have hcid_cases : cid = 121 ∨ cid = 130 ∨ cid = 203 ∨ cid = 235 := by
    unfold clean01_isD3Cid at hd3; simp only [Bool.or_eq_true, beq_iff_eq] at hd3; tauto
  have hor : (clean01_isH01Cid cid || clean01_isM5eCid cid || clean01_isMnteCid cid) = true := by
    rcases hcid_cases with rfl | rfl | rfl | rfl <;> decide
  have h5eq : (!clean01_isMnteCid cid) = clean01_isM5eCid cid := by
    rcases hcid_cases with rfl | rfl | rfl | rfl <;> decide
  simp only [hor, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  cases hpo : poolGet pid_out with
  | mk jp tLo =>
    cases jp with
    | m1 _ => rw [hpo] at hc; cases hc
    | std A =>
      rw [hpo] at hc
      by_cases htlo : (tLo != !clean01_isMnteCid cid) = true
      · simp [htlo] at hc
      · simp only [htlo, Bool.false_eq_true, ↓reduceIte, hd3] at hc
        rw [Bool.and_eq_true] at hc
        have htlo_eq : tLo = clean01_isM5eCid cid := by rw [← h5eq]; clear * - htlo; cases tLo <;> cases h : clean01_isMnteCid cid <;> simp_all
        have hd3c := hc.1; unfold clean01_checkD3Fast at hd3c
        by_cases hem0 : (em_out != 0) = true
        · simp [hem0] at hd3c
        · have hem0' : em_out = 0 := by simp at hem0; exact hem0
          simp only [hem0, Bool.false_eq_true, ↓reduceIte, hpin] at hd3c
          rw [Bool.and_eq_true] at hd3c
          have hem_in' : em_in ≠ 1 ∨ is_first = true := by
            have h1 := hd3c.1; simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at h1; exact h1
          refine ⟨hem0', hem_in', A, by rw [htlo_eq], ?_⟩
          unfold poolPrepNonM1; dsimp only
          have hext0 : (if (!is_first && !tL_in && !true) = true then 1 else 0) = 0 := by simp
          simp only [hext0, beq_self_eq_true, Bool.and_true, ↓reduceIte]
          have hd3p := hd3c.2
          cases hcl : (!is_first && em_in != 1)
          · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at hd3p ⊢; unfold DPEval.poolStepPlain13; apply poolLeBool_paretoMap3_fast; exact hd3p
          · simp only [hcl, ↓reduceIte] at hd3p ⊢; unfold DPEval.poolStepPlain13 poolCloseS13; apply poolLeBool_paretoMap4_fast; exact hd3p

theorem clean01_edge_d3_m1 {eid : Nat} (heid : eid < 4534)
    {pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hd3 : clean01_isD3Cid cid = true)
    {P14 : List DP14} {tL_in : Bool} (hpin : poolGet pid_in = (.m1 P14, tL_in)) :
    em_out = 0 ∧
    ∃ A : List DP13, poolGet pid_out = (.std A, clean01_isM5eCid cid) ∧
      poolLeBool DP13.leBool A
        (DPEval.poolStepPlain13 0 (clean01_isM5eCid cid) true false
          (DPEval.poolStepPlain13 1 true true false
            (DPEval.poolStepPlain13 0 true false false (poolCloseM1NonTri P14)))) = true := by
  have hc := clean01_edge_all eid heid; unfold clean01_checkEdgeOne at hc; rw [he] at hc; dsimp only at hc
  have hcid_cases : cid = 121 ∨ cid = 130 ∨ cid = 203 ∨ cid = 235 := by
    unfold clean01_isD3Cid at hd3; simp only [Bool.or_eq_true, beq_iff_eq] at hd3; tauto
  have hor : (clean01_isH01Cid cid || clean01_isM5eCid cid || clean01_isMnteCid cid) = true := by
    rcases hcid_cases with rfl | rfl | rfl | rfl <;> decide
  have h5eq : (!clean01_isMnteCid cid) = clean01_isM5eCid cid := by
    rcases hcid_cases with rfl | rfl | rfl | rfl <;> decide
  simp only [hor, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
  cases hpo : poolGet pid_out with
  | mk jp tLo =>
    cases jp with
    | m1 _ => rw [hpo] at hc; cases hc
    | std A =>
      rw [hpo] at hc
      by_cases htlo : (tLo != !clean01_isMnteCid cid) = true
      · simp [htlo] at hc
      · simp only [htlo, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, hd3] at hc
        have htlo_eq : tLo = clean01_isM5eCid cid := by rw [← h5eq]; clear * - htlo; cases tLo <;> cases h : clean01_isMnteCid cid <;> simp_all
        have hd3c := hc.1; unfold clean01_checkD3Fast at hd3c
        by_cases hem0 : (em_out != 0) = true
        · simp [hem0] at hd3c
        · have hem0' : em_out = 0 := by simp at hem0; exact hem0
          simp only [hem0, Bool.false_eq_true, ↓reduceIte, hpin] at hd3c
          refine ⟨hem0', A, by rw [htlo_eq], ?_⟩
          unfold DPEval.poolStepPlain13 poolCloseM1NonTri; apply poolLeBool_paretoMap4_fast; exact hd3c

theorem clean01_tgt_complete {g : Nat} (hg : g < clean01_NG) :
    clean01_checkTgtOne g = true := clean01_tgt_all g hg

theorem clean01_close_h1_LR {g : Nat} (hg : g < clean01_NG) (hlr : g ∈ clean01_lrNodes) :
    let s := clean01_gFS.get g
    poolLeBool DP13.leBool clean01_close0Pool
      (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0
        ((clean01_table 0).poolAt g)) = true := by
  have hc := List.all_eq_true.mp clean01_lr_ok g hlr
  set s := clean01_gFS.get g
  set sp := clean01_specId 0 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
  have hsp_all : ∀ b0 b1 b2 b3 : Bool,
      let sp' := (((0 * 2 + (if b0 then 1 else 0)) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)
      sp' < 80 ∧ (sp' % 2 == 1) = b3 ∧ ((sp' / 2) % 2 == 1) = b2 ∧ (((sp' / 2) / 2) % 2 == 1) = b1 ∧
      ((((sp' / 2) / 2) / 2) % 2 == 1) = b0 ∧ ((((sp' / 2) / 2) / 2) / 2) = 0 := by
    intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  obtain ⟨hsp_lt, h3, h2, h1, h0, hkd⟩ := hsp_all s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
  have hrow := clean01_exttbl_all sp hsp_lt
  unfold clean01_checkExtTblRow at hrow; dsimp only at hrow
  have h3' : (sp % 2 == 1) = s.merged := h3
  have h2' : ((sp / 2) % 2 == 1) = s.prev.hasL := h2
  have h1' : (((sp / 2) / 2) % 2 == 1) = s.prev.hasR := h1
  have h0' : ((((sp / 2) / 2) / 2) % 2 == 1) = s.prevPrev.hasR := h0
  have hkd' : ((((sp / 2) / 2) / 2) / 2) = 0 := hkd
  rw [h3', h2', h1', h0', hkd'] at hrow
  rw [clean01_table, mkFixTableV2_poolAt hg]
  exact poolExtFrontierByVExt_sound clean01_closePool_ok clean01_vext_all hc hrow

end Erdos1066.Lower19_72.CertRuleClean01
