module

public import Erdos1066.Lower19_72_CertRule_Mnti_Chk0
public import Erdos1066.Lower19_72_CertRule_Mnti_Chk1
public import Erdos1066.Lower19_72_CertRule_Mnti_Chk2
public import Erdos1066.Lower19_72_CertRule_Mnti_Chk3
public import Erdos1066.Lower19_72_CertRule_Tails_CornerL

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleMnti

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPM1 (DP14)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPCorner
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

private theorem mnti_canon_all : ∀ i < 24, (mnti_checkCanonItemOne) i = true := fun i hi =>
  if h : i < 12 then
    if h : i < 6 then
      if h : i < 3 then
        checkRangeFast_sound mnti_canon_chk_0 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_canon_chk_1 (by omega) (by omega)
    else
      if h : i < 9 then
        checkRangeFast_sound mnti_canon_chk_2 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_canon_chk_3 (by omega) (by omega)
  else
    if h : i < 18 then
      if h : i < 15 then
        checkRangeFast_sound mnti_canon_chk_4 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_canon_chk_5 (by omega) (by omega)
    else
      if h : i < 21 then
        checkRangeFast_sound mnti_canon_chk_6 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_canon_chk_7 (by omega) (by omega)

private theorem mnti_phATbl_all : ∀ i < 80, (mnti_checkPhATblRow) i = true := fun i hi =>
  if h : i < 40 then
    if h : i < 20 then
      if h : i < 10 then
        checkRangeFast_sound mnti_phATbl_chk_0 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_phATbl_chk_1 (by omega) (by omega)
    else
      if h : i < 30 then
        checkRangeFast_sound mnti_phATbl_chk_2 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_phATbl_chk_3 (by omega) (by omega)
  else
    if h : i < 60 then
      if h : i < 50 then
        checkRangeFast_sound mnti_phATbl_chk_4 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_phATbl_chk_5 (by omega) (by omega)
    else
      if h : i < 70 then
        checkRangeFast_sound mnti_phATbl_chk_6 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_phATbl_chk_7 (by omega) (by omega)

private theorem mnti_phBRunTbl_all : ∀ i < 160, (mnti_checkPhBRunTblRow) i = true := fun i hi =>
  if h : i < 80 then
    if h : i < 40 then
      if h : i < 20 then
        if h : i < 10 then
          checkRangeFast_sound mnti_phBRunTbl_chk_0 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phBRunTbl_chk_1 (by omega) (by omega)
      else
        if h : i < 30 then
          checkRangeFast_sound mnti_phBRunTbl_chk_2 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phBRunTbl_chk_3 (by omega) (by omega)
    else
      if h : i < 60 then
        if h : i < 50 then
          checkRangeFast_sound mnti_phBRunTbl_chk_4 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phBRunTbl_chk_5 (by omega) (by omega)
      else
        if h : i < 70 then
          checkRangeFast_sound mnti_phBRunTbl_chk_6 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phBRunTbl_chk_7 (by omega) (by omega)
  else
    if h : i < 120 then
      if h : i < 100 then
        if h : i < 90 then
          checkRangeFast_sound mnti_phBRunTbl_chk_8 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phBRunTbl_chk_9 (by omega) (by omega)
      else
        if h : i < 110 then
          checkRangeFast_sound mnti_phBRunTbl_chk_10 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phBRunTbl_chk_11 (by omega) (by omega)
    else
      if h : i < 140 then
        if h : i < 130 then
          checkRangeFast_sound mnti_phBRunTbl_chk_12 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phBRunTbl_chk_13 (by omega) (by omega)
      else
        if h : i < 150 then
          checkRangeFast_sound mnti_phBRunTbl_chk_14 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phBRunTbl_chk_15 (by omega) (by omega)

private theorem mnti_extTbl_all : ∀ i < 96, (mnti_checkExtTblRow) i = true := fun i hi =>
  if h : i < 48 then
    if h : i < 16 then
      checkRangeFast_sound mnti_extTbl_chk_0 (by omega) (by omega)
    else
      if h : i < 32 then
        checkRangeFast_sound mnti_extTbl_chk_1 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_extTbl_chk_2 (by omega) (by omega)
  else
    if h : i < 64 then
      checkRangeFast_sound mnti_extTbl_chk_3 (by omega) (by omega)
    else
      if h : i < 80 then
        checkRangeFast_sound mnti_extTbl_chk_4 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_extTbl_chk_5 (by omega) (by omega)

private theorem mnti_outPool_all : ∀ i < 2570, (mnti_checkOutPoolOne) i = true := fun i hi =>
  if h : i < 1144 then
    if h : i < 572 then
      if h : i < 286 then
        checkRangeFast_sound mnti_outPool_chk_0 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_outPool_chk_1 (by omega) (by omega)
    else
      if h : i < 858 then
        checkRangeFast_sound mnti_outPool_chk_2 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_outPool_chk_3 (by omega) (by omega)
  else
    if h : i < 1715 then
      if h : i < 1430 then
        checkRangeFast_sound mnti_outPool_chk_4 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_outPool_chk_5 (by omega) (by omega)
    else
      if h : i < 2000 then
        checkRangeFast_sound mnti_outPool_chk_6 (by omega) (by omega)
      else
        if h : i < 2285 then
          checkRangeFast_sound mnti_outPool_chk_7 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_outPool_chk_8 (by omega) (by omega)

private theorem mnti_stbl_all : ∀ i < 25, (checkStepTblRow mnti_stMap mnti_rcps mnti_stepTbl mnti_Ns) i = true := fun i hi =>
  if h : i < 13 then
    if h : i < 7 then
      checkRangeFast_sound mnti_stbl_chk_0 (by omega) (by omega)
    else
      checkRangeFast_sound mnti_stbl_chk_1 (by omega) (by omega)
  else
    if h : i < 19 then
      checkRangeFast_sound mnti_stbl_chk_2 (by omega) (by omega)
    else
      checkRangeFast_sound mnti_stbl_chk_3 (by omega) (by omega)

private theorem mnti_vst_all : ∀ i < 65589, (checkVStepAt mnti_Ns mnti_Nrcp mnti_vecs mnti_stepTbl mnti_vStep) i = true := fun i hi =>
  if h : i < 29364 then
    if h : i < 13302 then
      if h : i < 5790 then
        if h : i < 2549 then
          if h : i < 1121 then
            if h : i < 487 then
              if h : i < 241 then
                if h : i < 84 then
                  checkRangeFast_sound mnti_vst_chk_0 (by omega) (by omega)
                else
                  if h : i < 135 then
                    checkRangeFast_sound mnti_vst_chk_1 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_2 (by omega) (by omega)
              else
                if h : i < 371 then
                  if h : i < 296 then
                    checkRangeFast_sound mnti_vst_chk_3 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_4 (by omega) (by omega)
                else
                  if h : i < 433 then
                    checkRangeFast_sound mnti_vst_chk_5 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_6 (by omega) (by omega)
            else
              if h : i < 746 then
                if h : i < 571 then
                  checkRangeFast_sound mnti_vst_chk_7 (by omega) (by omega)
                else
                  if h : i < 665 then
                    checkRangeFast_sound mnti_vst_chk_8 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_9 (by omega) (by omega)
              else
                if h : i < 918 then
                  if h : i < 815 then
                    checkRangeFast_sound mnti_vst_chk_10 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_11 (by omega) (by omega)
                else
                  if h : i < 1023 then
                    checkRangeFast_sound mnti_vst_chk_12 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_13 (by omega) (by omega)
          else
            if h : i < 1820 then
              if h : i < 1421 then
                if h : i < 1195 then
                  checkRangeFast_sound mnti_vst_chk_14 (by omega) (by omega)
                else
                  if h : i < 1313 then
                    checkRangeFast_sound mnti_vst_chk_15 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_16 (by omega) (by omega)
              else
                if h : i < 1609 then
                  if h : i < 1529 then
                    checkRangeFast_sound mnti_vst_chk_17 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_18 (by omega) (by omega)
                else
                  if h : i < 1713 then
                    checkRangeFast_sound mnti_vst_chk_19 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_20 (by omega) (by omega)
            else
              if h : i < 2185 then
                if h : i < 2009 then
                  if h : i < 1941 then
                    checkRangeFast_sound mnti_vst_chk_21 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_22 (by omega) (by omega)
                else
                  if h : i < 2081 then
                    checkRangeFast_sound mnti_vst_chk_23 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_24 (by omega) (by omega)
              else
                if h : i < 2379 then
                  if h : i < 2292 then
                    checkRangeFast_sound mnti_vst_chk_25 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_26 (by omega) (by omega)
                else
                  if h : i < 2471 then
                    checkRangeFast_sound mnti_vst_chk_27 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_28 (by omega) (by omega)
        else
          if h : i < 4053 then
            if h : i < 3228 then
              if h : i < 2849 then
                if h : i < 2682 then
                  checkRangeFast_sound mnti_vst_chk_29 (by omega) (by omega)
                else
                  if h : i < 2788 then
                    checkRangeFast_sound mnti_vst_chk_30 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_31 (by omega) (by omega)
              else
                if h : i < 3058 then
                  if h : i < 2946 then
                    checkRangeFast_sound mnti_vst_chk_32 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_33 (by omega) (by omega)
                else
                  if h : i < 3142 then
                    checkRangeFast_sound mnti_vst_chk_34 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_35 (by omega) (by omega)
            else
              if h : i < 3575 then
                if h : i < 3359 then
                  checkRangeFast_sound mnti_vst_chk_36 (by omega) (by omega)
                else
                  if h : i < 3488 then
                    checkRangeFast_sound mnti_vst_chk_37 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_38 (by omega) (by omega)
              else
                if h : i < 3831 then
                  if h : i < 3700 then
                    checkRangeFast_sound mnti_vst_chk_39 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_40 (by omega) (by omega)
                else
                  if h : i < 3941 then
                    checkRangeFast_sound mnti_vst_chk_41 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_42 (by omega) (by omega)
          else
            if h : i < 4855 then
              if h : i < 4429 then
                if h : i < 4173 then
                  checkRangeFast_sound mnti_vst_chk_43 (by omega) (by omega)
                else
                  if h : i < 4305 then
                    checkRangeFast_sound mnti_vst_chk_44 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_45 (by omega) (by omega)
              else
                if h : i < 4645 then
                  if h : i < 4547 then
                    checkRangeFast_sound mnti_vst_chk_46 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_47 (by omega) (by omega)
                else
                  if h : i < 4751 then
                    checkRangeFast_sound mnti_vst_chk_48 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_49 (by omega) (by omega)
            else
              if h : i < 5299 then
                if h : i < 5074 then
                  if h : i < 4971 then
                    checkRangeFast_sound mnti_vst_chk_50 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_51 (by omega) (by omega)
                else
                  if h : i < 5184 then
                    checkRangeFast_sound mnti_vst_chk_52 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_53 (by omega) (by omega)
              else
                if h : i < 5529 then
                  if h : i < 5415 then
                    checkRangeFast_sound mnti_vst_chk_54 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_55 (by omega) (by omega)
                else
                  if h : i < 5670 then
                    checkRangeFast_sound mnti_vst_chk_56 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_57 (by omega) (by omega)
      else
        if h : i < 9487 then
          if h : i < 7564 then
            if h : i < 6669 then
              if h : i < 6159 then
                if h : i < 5922 then
                  checkRangeFast_sound mnti_vst_chk_58 (by omega) (by omega)
                else
                  if h : i < 6043 then
                    checkRangeFast_sound mnti_vst_chk_59 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_60 (by omega) (by omega)
              else
                if h : i < 6406 then
                  if h : i < 6286 then
                    checkRangeFast_sound mnti_vst_chk_61 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_62 (by omega) (by omega)
                else
                  if h : i < 6548 then
                    checkRangeFast_sound mnti_vst_chk_63 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_64 (by omega) (by omega)
            else
              if h : i < 7030 then
                if h : i < 6786 then
                  checkRangeFast_sound mnti_vst_chk_65 (by omega) (by omega)
                else
                  if h : i < 6907 then
                    checkRangeFast_sound mnti_vst_chk_66 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_67 (by omega) (by omega)
              else
                if h : i < 7301 then
                  if h : i < 7160 then
                    checkRangeFast_sound mnti_vst_chk_68 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_69 (by omega) (by omega)
                else
                  if h : i < 7434 then
                    checkRangeFast_sound mnti_vst_chk_70 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_71 (by omega) (by omega)
          else
            if h : i < 8414 then
              if h : i < 7881 then
                if h : i < 7687 then
                  checkRangeFast_sound mnti_vst_chk_72 (by omega) (by omega)
                else
                  if h : i < 7769 then
                    checkRangeFast_sound mnti_vst_chk_73 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_74 (by omega) (by omega)
              else
                if h : i < 8161 then
                  if h : i < 8022 then
                    checkRangeFast_sound mnti_vst_chk_75 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_76 (by omega) (by omega)
                else
                  if h : i < 8293 then
                    checkRangeFast_sound mnti_vst_chk_77 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_78 (by omega) (by omega)
            else
              if h : i < 8962 then
                if h : i < 8697 then
                  if h : i < 8555 then
                    checkRangeFast_sound mnti_vst_chk_79 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_80 (by omega) (by omega)
                else
                  if h : i < 8820 then
                    checkRangeFast_sound mnti_vst_chk_81 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_82 (by omega) (by omega)
              else
                if h : i < 9232 then
                  if h : i < 9108 then
                    checkRangeFast_sound mnti_vst_chk_83 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_84 (by omega) (by omega)
                else
                  if h : i < 9356 then
                    checkRangeFast_sound mnti_vst_chk_85 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_86 (by omega) (by omega)
        else
          if h : i < 11313 then
            if h : i < 10377 then
              if h : i < 9864 then
                if h : i < 9620 then
                  checkRangeFast_sound mnti_vst_chk_87 (by omega) (by omega)
                else
                  if h : i < 9734 then
                    checkRangeFast_sound mnti_vst_chk_88 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_89 (by omega) (by omega)
              else
                if h : i < 10121 then
                  if h : i < 9997 then
                    checkRangeFast_sound mnti_vst_chk_90 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_91 (by omega) (by omega)
                else
                  if h : i < 10236 then
                    checkRangeFast_sound mnti_vst_chk_92 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_93 (by omega) (by omega)
            else
              if h : i < 10771 then
                if h : i < 10497 then
                  checkRangeFast_sound mnti_vst_chk_94 (by omega) (by omega)
                else
                  if h : i < 10634 then
                    checkRangeFast_sound mnti_vst_chk_95 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_96 (by omega) (by omega)
              else
                if h : i < 11029 then
                  if h : i < 10914 then
                    checkRangeFast_sound mnti_vst_chk_97 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_98 (by omega) (by omega)
                else
                  if h : i < 11161 then
                    checkRangeFast_sound mnti_vst_chk_99 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_100 (by omega) (by omega)
          else
            if h : i < 12246 then
              if h : i < 11722 then
                if h : i < 11452 then
                  checkRangeFast_sound mnti_vst_chk_101 (by omega) (by omega)
                else
                  if h : i < 11595 then
                    checkRangeFast_sound mnti_vst_chk_102 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_103 (by omega) (by omega)
              else
                if h : i < 11983 then
                  if h : i < 11862 then
                    checkRangeFast_sound mnti_vst_chk_104 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_105 (by omega) (by omega)
                else
                  if h : i < 12110 then
                    checkRangeFast_sound mnti_vst_chk_106 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_107 (by omega) (by omega)
            else
              if h : i < 12768 then
                if h : i < 12514 then
                  if h : i < 12371 then
                    checkRangeFast_sound mnti_vst_chk_108 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_109 (by omega) (by omega)
                else
                  if h : i < 12646 then
                    checkRangeFast_sound mnti_vst_chk_110 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_111 (by omega) (by omega)
              else
                if h : i < 13014 then
                  if h : i < 12900 then
                    checkRangeFast_sound mnti_vst_chk_112 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_113 (by omega) (by omega)
                else
                  if h : i < 13160 then
                    checkRangeFast_sound mnti_vst_chk_114 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_115 (by omega) (by omega)
    else
      if h : i < 21847 then
        if h : i < 17082 then
          if h : i < 15155 then
            if h : i < 14223 then
              if h : i < 13691 then
                if h : i < 13426 then
                  checkRangeFast_sound mnti_vst_chk_116 (by omega) (by omega)
                else
                  if h : i < 13564 then
                    checkRangeFast_sound mnti_vst_chk_117 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_118 (by omega) (by omega)
              else
                if h : i < 13961 then
                  if h : i < 13829 then
                    checkRangeFast_sound mnti_vst_chk_119 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_120 (by omega) (by omega)
                else
                  if h : i < 14098 then
                    checkRangeFast_sound mnti_vst_chk_121 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_122 (by omega) (by omega)
            else
              if h : i < 14627 then
                if h : i < 14340 then
                  checkRangeFast_sound mnti_vst_chk_123 (by omega) (by omega)
                else
                  if h : i < 14469 then
                    checkRangeFast_sound mnti_vst_chk_124 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_125 (by omega) (by omega)
              else
                if h : i < 14918 then
                  if h : i < 14775 then
                    checkRangeFast_sound mnti_vst_chk_126 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_127 (by omega) (by omega)
                else
                  if h : i < 15036 then
                    checkRangeFast_sound mnti_vst_chk_128 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_129 (by omega) (by omega)
          else
            if h : i < 16093 then
              if h : i < 15522 then
                if h : i < 15275 then
                  checkRangeFast_sound mnti_vst_chk_130 (by omega) (by omega)
                else
                  if h : i < 15400 then
                    checkRangeFast_sound mnti_vst_chk_131 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_132 (by omega) (by omega)
              else
                if h : i < 15833 then
                  if h : i < 15689 then
                    checkRangeFast_sound mnti_vst_chk_133 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_134 (by omega) (by omega)
                else
                  if h : i < 15967 then
                    checkRangeFast_sound mnti_vst_chk_135 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_136 (by omega) (by omega)
            else
              if h : i < 16565 then
                if h : i < 16326 then
                  if h : i < 16205 then
                    checkRangeFast_sound mnti_vst_chk_137 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_138 (by omega) (by omega)
                else
                  if h : i < 16434 then
                    checkRangeFast_sound mnti_vst_chk_139 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_140 (by omega) (by omega)
              else
                if h : i < 16823 then
                  if h : i < 16699 then
                    checkRangeFast_sound mnti_vst_chk_141 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_142 (by omega) (by omega)
                else
                  if h : i < 16957 then
                    checkRangeFast_sound mnti_vst_chk_143 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_144 (by omega) (by omega)
        else
          if h : i < 19287 then
            if h : i < 18171 then
              if h : i < 17510 then
                if h : i < 17217 then
                  checkRangeFast_sound mnti_vst_chk_145 (by omega) (by omega)
                else
                  if h : i < 17354 then
                    checkRangeFast_sound mnti_vst_chk_146 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_147 (by omega) (by omega)
              else
                if h : i < 17849 then
                  if h : i < 17686 then
                    checkRangeFast_sound mnti_vst_chk_148 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_149 (by omega) (by omega)
                else
                  if h : i < 18024 then
                    checkRangeFast_sound mnti_vst_chk_150 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_151 (by omega) (by omega)
            else
              if h : i < 18640 then
                if h : i < 18336 then
                  checkRangeFast_sound mnti_vst_chk_152 (by omega) (by omega)
                else
                  if h : i < 18493 then
                    checkRangeFast_sound mnti_vst_chk_153 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_154 (by omega) (by omega)
              else
                if h : i < 18965 then
                  if h : i < 18796 then
                    checkRangeFast_sound mnti_vst_chk_155 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_156 (by omega) (by omega)
                else
                  if h : i < 19139 then
                    checkRangeFast_sound mnti_vst_chk_157 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_158 (by omega) (by omega)
          else
            if h : i < 20505 then
              if h : i < 19835 then
                if h : i < 19482 then
                  checkRangeFast_sound mnti_vst_chk_159 (by omega) (by omega)
                else
                  if h : i < 19624 then
                    checkRangeFast_sound mnti_vst_chk_160 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_161 (by omega) (by omega)
              else
                if h : i < 20161 then
                  if h : i < 19972 then
                    checkRangeFast_sound mnti_vst_chk_162 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_163 (by omega) (by omega)
                else
                  if h : i < 20316 then
                    checkRangeFast_sound mnti_vst_chk_164 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_165 (by omega) (by omega)
            else
              if h : i < 21449 then
                if h : i < 20843 then
                  if h : i < 20658 then
                    checkRangeFast_sound mnti_vst_chk_166 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_167 (by omega) (by omega)
                else
                  if h : i < 21002 then
                    checkRangeFast_sound mnti_vst_chk_168 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_169 (by omega) (by omega)
              else
                if h : i < 21643 then
                  if h : i < 21532 then
                    checkRangeFast_sound mnti_vst_chk_170 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_171 (by omega) (by omega)
                else
                  if h : i < 21723 then
                    checkRangeFast_sound mnti_vst_chk_172 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_173 (by omega) (by omega)
      else
        if h : i < 25300 then
          if h : i < 23446 then
            if h : i < 22615 then
              if h : i < 22157 then
                if h : i < 21959 then
                  checkRangeFast_sound mnti_vst_chk_174 (by omega) (by omega)
                else
                  if h : i < 22055 then
                    checkRangeFast_sound mnti_vst_chk_175 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_176 (by omega) (by omega)
              else
                if h : i < 22376 then
                  if h : i < 22268 then
                    checkRangeFast_sound mnti_vst_chk_177 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_178 (by omega) (by omega)
                else
                  if h : i < 22497 then
                    checkRangeFast_sound mnti_vst_chk_179 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_180 (by omega) (by omega)
            else
              if h : i < 22965 then
                if h : i < 22725 then
                  checkRangeFast_sound mnti_vst_chk_181 (by omega) (by omega)
                else
                  if h : i < 22841 then
                    checkRangeFast_sound mnti_vst_chk_182 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_183 (by omega) (by omega)
              else
                if h : i < 23186 then
                  if h : i < 23071 then
                    checkRangeFast_sound mnti_vst_chk_184 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_185 (by omega) (by omega)
                else
                  if h : i < 23317 then
                    checkRangeFast_sound mnti_vst_chk_186 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_187 (by omega) (by omega)
          else
            if h : i < 24314 then
              if h : i < 23800 then
                if h : i < 23561 then
                  checkRangeFast_sound mnti_vst_chk_188 (by omega) (by omega)
                else
                  if h : i < 23683 then
                    checkRangeFast_sound mnti_vst_chk_189 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_190 (by omega) (by omega)
              else
                if h : i < 24041 then
                  if h : i < 23917 then
                    checkRangeFast_sound mnti_vst_chk_191 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_192 (by omega) (by omega)
                else
                  if h : i < 24170 then
                    checkRangeFast_sound mnti_vst_chk_193 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_194 (by omega) (by omega)
            else
              if h : i < 24799 then
                if h : i < 24565 then
                  if h : i < 24436 then
                    checkRangeFast_sound mnti_vst_chk_195 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_196 (by omega) (by omega)
                else
                  if h : i < 24700 then
                    checkRangeFast_sound mnti_vst_chk_197 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_198 (by omega) (by omega)
              else
                if h : i < 25050 then
                  if h : i < 24909 then
                    checkRangeFast_sound mnti_vst_chk_199 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_200 (by omega) (by omega)
                else
                  if h : i < 25181 then
                    checkRangeFast_sound mnti_vst_chk_201 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_202 (by omega) (by omega)
        else
          if h : i < 27235 then
            if h : i < 26331 then
              if h : i < 25719 then
                if h : i < 25452 then
                  checkRangeFast_sound mnti_vst_chk_203 (by omega) (by omega)
                else
                  if h : i < 25609 then
                    checkRangeFast_sound mnti_vst_chk_204 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_205 (by omega) (by omega)
              else
                if h : i < 26015 then
                  if h : i < 25862 then
                    checkRangeFast_sound mnti_vst_chk_206 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_207 (by omega) (by omega)
                else
                  if h : i < 26186 then
                    checkRangeFast_sound mnti_vst_chk_208 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_209 (by omega) (by omega)
            else
              if h : i < 26715 then
                if h : i < 26454 then
                  checkRangeFast_sound mnti_vst_chk_210 (by omega) (by omega)
                else
                  if h : i < 26582 then
                    checkRangeFast_sound mnti_vst_chk_211 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_212 (by omega) (by omega)
              else
                if h : i < 26984 then
                  if h : i < 26857 then
                    checkRangeFast_sound mnti_vst_chk_213 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_214 (by omega) (by omega)
                else
                  if h : i < 27102 then
                    checkRangeFast_sound mnti_vst_chk_215 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_216 (by omega) (by omega)
          else
            if h : i < 28240 then
              if h : i < 27650 then
                if h : i < 27364 then
                  checkRangeFast_sound mnti_vst_chk_217 (by omega) (by omega)
                else
                  if h : i < 27511 then
                    checkRangeFast_sound mnti_vst_chk_218 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_219 (by omega) (by omega)
              else
                if h : i < 27971 then
                  if h : i < 27815 then
                    checkRangeFast_sound mnti_vst_chk_220 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_221 (by omega) (by omega)
                else
                  if h : i < 28099 then
                    checkRangeFast_sound mnti_vst_chk_222 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_223 (by omega) (by omega)
            else
              if h : i < 28802 then
                if h : i < 28505 then
                  if h : i < 28355 then
                    checkRangeFast_sound mnti_vst_chk_224 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_225 (by omega) (by omega)
                else
                  if h : i < 28649 then
                    checkRangeFast_sound mnti_vst_chk_226 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_227 (by omega) (by omega)
              else
                if h : i < 29066 then
                  if h : i < 28930 then
                    checkRangeFast_sound mnti_vst_chk_228 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_229 (by omega) (by omega)
                else
                  if h : i < 29229 then
                    checkRangeFast_sound mnti_vst_chk_230 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_231 (by omega) (by omega)
  else
    if h : i < 46475 then
      if h : i < 37729 then
        if h : i < 33497 then
          if h : i < 31368 then
            if h : i < 30361 then
              if h : i < 29824 then
                if h : i < 29514 then
                  checkRangeFast_sound mnti_vst_chk_232 (by omega) (by omega)
                else
                  if h : i < 29657 then
                    checkRangeFast_sound mnti_vst_chk_233 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_234 (by omega) (by omega)
              else
                if h : i < 30082 then
                  if h : i < 29963 then
                    checkRangeFast_sound mnti_vst_chk_235 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_236 (by omega) (by omega)
                else
                  if h : i < 30230 then
                    checkRangeFast_sound mnti_vst_chk_237 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_238 (by omega) (by omega)
            else
              if h : i < 30793 then
                if h : i < 30494 then
                  checkRangeFast_sound mnti_vst_chk_239 (by omega) (by omega)
                else
                  if h : i < 30639 then
                    checkRangeFast_sound mnti_vst_chk_240 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_241 (by omega) (by omega)
              else
                if h : i < 31063 then
                  if h : i < 30924 then
                    checkRangeFast_sound mnti_vst_chk_242 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_243 (by omega) (by omega)
                else
                  if h : i < 31203 then
                    checkRangeFast_sound mnti_vst_chk_244 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_245 (by omega) (by omega)
          else
            if h : i < 32365 then
              if h : i < 31800 then
                if h : i < 31514 then
                  checkRangeFast_sound mnti_vst_chk_246 (by omega) (by omega)
                else
                  if h : i < 31658 then
                    checkRangeFast_sound mnti_vst_chk_247 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_248 (by omega) (by omega)
              else
                if h : i < 32087 then
                  if h : i < 31941 then
                    checkRangeFast_sound mnti_vst_chk_249 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_250 (by omega) (by omega)
                else
                  if h : i < 32235 then
                    checkRangeFast_sound mnti_vst_chk_251 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_252 (by omega) (by omega)
            else
              if h : i < 32967 then
                if h : i < 32673 then
                  if h : i < 32517 then
                    checkRangeFast_sound mnti_vst_chk_253 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_254 (by omega) (by omega)
                else
                  if h : i < 32819 then
                    checkRangeFast_sound mnti_vst_chk_255 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_256 (by omega) (by omega)
              else
                if h : i < 33201 then
                  if h : i < 33099 then
                    checkRangeFast_sound mnti_vst_chk_257 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_258 (by omega) (by omega)
                else
                  if h : i < 33358 then
                    checkRangeFast_sound mnti_vst_chk_259 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_260 (by omega) (by omega)
        else
          if h : i < 35533 then
            if h : i < 34550 then
              if h : i < 33943 then
                if h : i < 33650 then
                  checkRangeFast_sound mnti_vst_chk_261 (by omega) (by omega)
                else
                  if h : i < 33804 then
                    checkRangeFast_sound mnti_vst_chk_262 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_263 (by omega) (by omega)
              else
                if h : i < 34232 then
                  if h : i < 34085 then
                    checkRangeFast_sound mnti_vst_chk_264 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_265 (by omega) (by omega)
                else
                  if h : i < 34385 then
                    checkRangeFast_sound mnti_vst_chk_266 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_267 (by omega) (by omega)
            else
              if h : i < 34992 then
                if h : i < 34715 then
                  checkRangeFast_sound mnti_vst_chk_268 (by omega) (by omega)
                else
                  if h : i < 34854 then
                    checkRangeFast_sound mnti_vst_chk_269 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_270 (by omega) (by omega)
              else
                if h : i < 35249 then
                  if h : i < 35131 then
                    checkRangeFast_sound mnti_vst_chk_271 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_272 (by omega) (by omega)
                else
                  if h : i < 35393 then
                    checkRangeFast_sound mnti_vst_chk_273 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_274 (by omega) (by omega)
          else
            if h : i < 36548 then
              if h : i < 35952 then
                if h : i < 35664 then
                  checkRangeFast_sound mnti_vst_chk_275 (by omega) (by omega)
                else
                  if h : i < 35807 then
                    checkRangeFast_sound mnti_vst_chk_276 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_277 (by omega) (by omega)
              else
                if h : i < 36235 then
                  if h : i < 36103 then
                    checkRangeFast_sound mnti_vst_chk_278 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_279 (by omega) (by omega)
                else
                  if h : i < 36378 then
                    checkRangeFast_sound mnti_vst_chk_280 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_281 (by omega) (by omega)
            else
              if h : i < 37149 then
                if h : i < 36851 then
                  if h : i < 36714 then
                    checkRangeFast_sound mnti_vst_chk_282 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_283 (by omega) (by omega)
                else
                  if h : i < 37002 then
                    checkRangeFast_sound mnti_vst_chk_284 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_285 (by omega) (by omega)
              else
                if h : i < 37450 then
                  if h : i < 37286 then
                    checkRangeFast_sound mnti_vst_chk_286 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_287 (by omega) (by omega)
                else
                  if h : i < 37591 then
                    checkRangeFast_sound mnti_vst_chk_288 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_289 (by omega) (by omega)
      else
        if h : i < 41886 then
          if h : i < 39703 then
            if h : i < 38743 then
              if h : i < 38142 then
                if h : i < 37861 then
                  checkRangeFast_sound mnti_vst_chk_290 (by omega) (by omega)
                else
                  if h : i < 37999 then
                    checkRangeFast_sound mnti_vst_chk_291 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_292 (by omega) (by omega)
              else
                if h : i < 38457 then
                  if h : i < 38316 then
                    checkRangeFast_sound mnti_vst_chk_293 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_294 (by omega) (by omega)
                else
                  if h : i < 38604 then
                    checkRangeFast_sound mnti_vst_chk_295 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_296 (by omega) (by omega)
            else
              if h : i < 39166 then
                if h : i < 38886 then
                  checkRangeFast_sound mnti_vst_chk_297 (by omega) (by omega)
                else
                  if h : i < 39020 then
                    checkRangeFast_sound mnti_vst_chk_298 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_299 (by omega) (by omega)
              else
                if h : i < 39419 then
                  if h : i < 39288 then
                    checkRangeFast_sound mnti_vst_chk_300 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_301 (by omega) (by omega)
                else
                  if h : i < 39557 then
                    checkRangeFast_sound mnti_vst_chk_302 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_303 (by omega) (by omega)
          else
            if h : i < 40730 then
              if h : i < 40158 then
                if h : i < 39859 then
                  checkRangeFast_sound mnti_vst_chk_304 (by omega) (by omega)
                else
                  if h : i < 40009 then
                    checkRangeFast_sound mnti_vst_chk_305 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_306 (by omega) (by omega)
              else
                if h : i < 40473 then
                  if h : i < 40300 then
                    checkRangeFast_sound mnti_vst_chk_307 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_308 (by omega) (by omega)
                else
                  if h : i < 40607 then
                    checkRangeFast_sound mnti_vst_chk_309 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_310 (by omega) (by omega)
            else
              if h : i < 41307 then
                if h : i < 41021 then
                  if h : i < 40876 then
                    checkRangeFast_sound mnti_vst_chk_311 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_312 (by omega) (by omega)
                else
                  if h : i < 41169 then
                    checkRangeFast_sound mnti_vst_chk_313 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_314 (by omega) (by omega)
              else
                if h : i < 41609 then
                  if h : i < 41440 then
                    checkRangeFast_sound mnti_vst_chk_315 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_316 (by omega) (by omega)
                else
                  if h : i < 41734 then
                    checkRangeFast_sound mnti_vst_chk_317 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_318 (by omega) (by omega)
        else
          if h : i < 44084 then
            if h : i < 42927 then
              if h : i < 42321 then
                if h : i < 42027 then
                  checkRangeFast_sound mnti_vst_chk_319 (by omega) (by omega)
                else
                  if h : i < 42173 then
                    checkRangeFast_sound mnti_vst_chk_320 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_321 (by omega) (by omega)
              else
                if h : i < 42630 then
                  if h : i < 42471 then
                    checkRangeFast_sound mnti_vst_chk_322 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_323 (by omega) (by omega)
                else
                  if h : i < 42780 then
                    checkRangeFast_sound mnti_vst_chk_324 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_325 (by omega) (by omega)
            else
              if h : i < 43384 then
                if h : i < 43072 then
                  checkRangeFast_sound mnti_vst_chk_326 (by omega) (by omega)
                else
                  if h : i < 43223 then
                    checkRangeFast_sound mnti_vst_chk_327 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_328 (by omega) (by omega)
              else
                if h : i < 43748 then
                  if h : i < 43571 then
                    checkRangeFast_sound mnti_vst_chk_329 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_330 (by omega) (by omega)
                else
                  if h : i < 43905 then
                    checkRangeFast_sound mnti_vst_chk_331 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_332 (by omega) (by omega)
          else
            if h : i < 45175 then
              if h : i < 44555 then
                if h : i < 44244 then
                  checkRangeFast_sound mnti_vst_chk_333 (by omega) (by omega)
                else
                  if h : i < 44392 then
                    checkRangeFast_sound mnti_vst_chk_334 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_335 (by omega) (by omega)
              else
                if h : i < 44879 then
                  if h : i < 44722 then
                    checkRangeFast_sound mnti_vst_chk_336 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_337 (by omega) (by omega)
                else
                  if h : i < 45020 then
                    checkRangeFast_sound mnti_vst_chk_338 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_339 (by omega) (by omega)
            else
              if h : i < 45803 then
                if h : i < 45486 then
                  if h : i < 45316 then
                    checkRangeFast_sound mnti_vst_chk_340 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_341 (by omega) (by omega)
                else
                  if h : i < 45667 then
                    checkRangeFast_sound mnti_vst_chk_342 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_343 (by omega) (by omega)
              else
                if h : i < 46125 then
                  if h : i < 45989 then
                    checkRangeFast_sound mnti_vst_chk_344 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_345 (by omega) (by omega)
                else
                  if h : i < 46305 then
                    checkRangeFast_sound mnti_vst_chk_346 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_347 (by omega) (by omega)
    else
      if h : i < 55820 then
        if h : i < 51438 then
          if h : i < 48869 then
            if h : i < 47845 then
              if h : i < 46995 then
                if h : i < 46642 then
                  checkRangeFast_sound mnti_vst_chk_348 (by omega) (by omega)
                else
                  if h : i < 46801 then
                    checkRangeFast_sound mnti_vst_chk_349 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_350 (by omega) (by omega)
              else
                if h : i < 47608 then
                  if h : i < 47297 then
                    checkRangeFast_sound mnti_vst_chk_351 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_352 (by omega) (by omega)
                else
                  if h : i < 47720 then
                    checkRangeFast_sound mnti_vst_chk_353 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_354 (by omega) (by omega)
            else
              if h : i < 48274 then
                if h : i < 47972 then
                  checkRangeFast_sound mnti_vst_chk_355 (by omega) (by omega)
                else
                  if h : i < 48121 then
                    checkRangeFast_sound mnti_vst_chk_356 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_357 (by omega) (by omega)
              else
                if h : i < 48560 then
                  if h : i < 48398 then
                    checkRangeFast_sound mnti_vst_chk_358 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_359 (by omega) (by omega)
                else
                  if h : i < 48721 then
                    checkRangeFast_sound mnti_vst_chk_360 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_361 (by omega) (by omega)
          else
            if h : i < 50027 then
              if h : i < 49350 then
                if h : i < 49032 then
                  checkRangeFast_sound mnti_vst_chk_362 (by omega) (by omega)
                else
                  if h : i < 49187 then
                    checkRangeFast_sound mnti_vst_chk_363 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_364 (by omega) (by omega)
              else
                if h : i < 49697 then
                  if h : i < 49529 then
                    checkRangeFast_sound mnti_vst_chk_365 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_366 (by omega) (by omega)
                else
                  if h : i < 49878 then
                    checkRangeFast_sound mnti_vst_chk_367 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_368 (by omega) (by omega)
            else
              if h : i < 50677 then
                if h : i < 50335 then
                  if h : i < 50186 then
                    checkRangeFast_sound mnti_vst_chk_369 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_370 (by omega) (by omega)
                else
                  if h : i < 50486 then
                    checkRangeFast_sound mnti_vst_chk_371 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_372 (by omega) (by omega)
              else
                if h : i < 51070 then
                  if h : i < 50843 then
                    checkRangeFast_sound mnti_vst_chk_373 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_374 (by omega) (by omega)
                else
                  if h : i < 51264 then
                    checkRangeFast_sound mnti_vst_chk_375 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_376 (by omega) (by omega)
        else
          if h : i < 53741 then
            if h : i < 52603 then
              if h : i < 51950 then
                if h : i < 51614 then
                  checkRangeFast_sound mnti_vst_chk_377 (by omega) (by omega)
                else
                  if h : i < 51782 then
                    checkRangeFast_sound mnti_vst_chk_378 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_379 (by omega) (by omega)
              else
                if h : i < 52268 then
                  if h : i < 52112 then
                    checkRangeFast_sound mnti_vst_chk_380 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_381 (by omega) (by omega)
                else
                  if h : i < 52438 then
                    checkRangeFast_sound mnti_vst_chk_382 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_383 (by omega) (by omega)
            else
              if h : i < 53079 then
                if h : i < 52756 then
                  checkRangeFast_sound mnti_vst_chk_384 (by omega) (by omega)
                else
                  if h : i < 52942 then
                    checkRangeFast_sound mnti_vst_chk_385 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_386 (by omega) (by omega)
              else
                if h : i < 53446 then
                  if h : i < 53271 then
                    checkRangeFast_sound mnti_vst_chk_387 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_388 (by omega) (by omega)
                else
                  if h : i < 53661 then
                    checkRangeFast_sound mnti_vst_chk_389 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_390 (by omega) (by omega)
          else
            if h : i < 54575 then
              if h : i < 54091 then
                if h : i < 53852 then
                  checkRangeFast_sound mnti_vst_chk_391 (by omega) (by omega)
                else
                  if h : i < 53965 then
                    checkRangeFast_sound mnti_vst_chk_392 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_393 (by omega) (by omega)
              else
                if h : i < 54319 then
                  if h : i < 54202 then
                    checkRangeFast_sound mnti_vst_chk_394 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_395 (by omega) (by omega)
                else
                  if h : i < 54457 then
                    checkRangeFast_sound mnti_vst_chk_396 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_397 (by omega) (by omega)
            else
              if h : i < 55143 then
                if h : i < 54861 then
                  if h : i < 54721 then
                    checkRangeFast_sound mnti_vst_chk_398 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_399 (by omega) (by omega)
                else
                  if h : i < 55001 then
                    checkRangeFast_sound mnti_vst_chk_400 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_401 (by omega) (by omega)
              else
                if h : i < 55456 then
                  if h : i < 55299 then
                    checkRangeFast_sound mnti_vst_chk_402 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_403 (by omega) (by omega)
                else
                  if h : i < 55631 then
                    checkRangeFast_sound mnti_vst_chk_404 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_405 (by omega) (by omega)
      else
        if h : i < 60263 then
          if h : i < 57924 then
            if h : i < 56994 then
              if h : i < 56336 then
                if h : i < 55996 then
                  checkRangeFast_sound mnti_vst_chk_406 (by omega) (by omega)
                else
                  if h : i < 56169 then
                    checkRangeFast_sound mnti_vst_chk_407 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_408 (by omega) (by omega)
              else
                if h : i < 56644 then
                  if h : i < 56493 then
                    checkRangeFast_sound mnti_vst_chk_409 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_410 (by omega) (by omega)
                else
                  if h : i < 56845 then
                    checkRangeFast_sound mnti_vst_chk_411 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_412 (by omega) (by omega)
            else
              if h : i < 57349 then
                if h : i < 57114 then
                  checkRangeFast_sound mnti_vst_chk_413 (by omega) (by omega)
                else
                  if h : i < 57215 then
                    checkRangeFast_sound mnti_vst_chk_414 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_415 (by omega) (by omega)
              else
                if h : i < 57630 then
                  if h : i < 57495 then
                    checkRangeFast_sound mnti_vst_chk_416 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_417 (by omega) (by omega)
                else
                  if h : i < 57771 then
                    checkRangeFast_sound mnti_vst_chk_418 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_419 (by omega) (by omega)
          else
            if h : i < 58985 then
              if h : i < 58381 then
                if h : i < 58063 then
                  checkRangeFast_sound mnti_vst_chk_420 (by omega) (by omega)
                else
                  if h : i < 58222 then
                    checkRangeFast_sound mnti_vst_chk_421 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_422 (by omega) (by omega)
              else
                if h : i < 58699 then
                  if h : i < 58528 then
                    checkRangeFast_sound mnti_vst_chk_423 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_424 (by omega) (by omega)
                else
                  if h : i < 58831 then
                    checkRangeFast_sound mnti_vst_chk_425 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_426 (by omega) (by omega)
            else
              if h : i < 59623 then
                if h : i < 59290 then
                  if h : i < 59126 then
                    checkRangeFast_sound mnti_vst_chk_427 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_428 (by omega) (by omega)
                else
                  if h : i < 59446 then
                    checkRangeFast_sound mnti_vst_chk_429 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_430 (by omega) (by omega)
              else
                if h : i < 59923 then
                  if h : i < 59776 then
                    checkRangeFast_sound mnti_vst_chk_431 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_432 (by omega) (by omega)
                else
                  if h : i < 60068 then
                    checkRangeFast_sound mnti_vst_chk_433 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_434 (by omega) (by omega)
        else
          if h : i < 62856 then
            if h : i < 61480 then
              if h : i < 60750 then
                if h : i < 60411 then
                  checkRangeFast_sound mnti_vst_chk_435 (by omega) (by omega)
                else
                  if h : i < 60540 then
                    checkRangeFast_sound mnti_vst_chk_436 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_437 (by omega) (by omega)
              else
                if h : i < 61138 then
                  if h : i < 60929 then
                    checkRangeFast_sound mnti_vst_chk_438 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_439 (by omega) (by omega)
                else
                  if h : i < 61307 then
                    checkRangeFast_sound mnti_vst_chk_440 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_441 (by omega) (by omega)
            else
              if h : i < 62180 then
                if h : i < 61811 then
                  if h : i < 61643 then
                    checkRangeFast_sound mnti_vst_chk_442 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_443 (by omega) (by omega)
                else
                  if h : i < 61992 then
                    checkRangeFast_sound mnti_vst_chk_444 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_445 (by omega) (by omega)
              else
                if h : i < 62510 then
                  if h : i < 62324 then
                    checkRangeFast_sound mnti_vst_chk_446 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_447 (by omega) (by omega)
                else
                  if h : i < 62698 then
                    checkRangeFast_sound mnti_vst_chk_448 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_449 (by omega) (by omega)
          else
            if h : i < 64147 then
              if h : i < 63509 then
                if h : i < 63257 then
                  checkRangeFast_sound mnti_vst_chk_450 (by omega) (by omega)
                else
                  if h : i < 63379 then
                    checkRangeFast_sound mnti_vst_chk_451 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_452 (by omega) (by omega)
              else
                if h : i < 63806 then
                  if h : i < 63651 then
                    checkRangeFast_sound mnti_vst_chk_453 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_454 (by omega) (by omega)
                else
                  if h : i < 63977 then
                    checkRangeFast_sound mnti_vst_chk_455 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_456 (by omega) (by omega)
            else
              if h : i < 64866 then
                if h : i < 64527 then
                  if h : i < 64310 then
                    checkRangeFast_sound mnti_vst_chk_457 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_458 (by omega) (by omega)
                else
                  if h : i < 64691 then
                    checkRangeFast_sound mnti_vst_chk_459 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_460 (by omega) (by omega)
              else
                if h : i < 65237 then
                  if h : i < 65077 then
                    checkRangeFast_sound mnti_vst_chk_461 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_462 (by omega) (by omega)
                else
                  if h : i < 65408 then
                    checkRangeFast_sound mnti_vst_chk_463 (by omega) (by omega)
                  else
                    checkRangeFast_sound mnti_vst_chk_464 (by omega) (by omega)

private theorem mnti_pe_all : ∀ i < 23044, (checkPEdgeByVStepAt mnti_Mv mnti_pools mnti_vStep mnti_peByP1) i = true := fun i hi =>
  if h : i < 11474 then
    if h : i < 5908 then
      if h : i < 3670 then
        if h : i < 2145 then
          if h : i < 892 then
            if h : i < 353 then
              if h : i < 55 then
                checkRangeFast_sound mnti_pe_chk_0 (by omega) (by omega)
              else
                if h : i < 212 then
                  checkRangeFast_sound mnti_pe_chk_1 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_2 (by omega) (by omega)
            else
              if h : i < 521 then
                checkRangeFast_sound mnti_pe_chk_3 (by omega) (by omega)
              else
                if h : i < 696 then
                  checkRangeFast_sound mnti_pe_chk_4 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_5 (by omega) (by omega)
          else
            if h : i < 1432 then
              if h : i < 1046 then
                checkRangeFast_sound mnti_pe_chk_6 (by omega) (by omega)
              else
                if h : i < 1230 then
                  checkRangeFast_sound mnti_pe_chk_7 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_8 (by omega) (by omega)
            else
              if h : i < 1805 then
                if h : i < 1611 then
                  checkRangeFast_sound mnti_pe_chk_9 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_10 (by omega) (by omega)
              else
                if h : i < 1965 then
                  checkRangeFast_sound mnti_pe_chk_11 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_12 (by omega) (by omega)
        else
          if h : i < 2937 then
            if h : i < 2573 then
              if h : i < 2302 then
                checkRangeFast_sound mnti_pe_chk_13 (by omega) (by omega)
              else
                if h : i < 2430 then
                  checkRangeFast_sound mnti_pe_chk_14 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_15 (by omega) (by omega)
            else
              if h : i < 2703 then
                checkRangeFast_sound mnti_pe_chk_16 (by omega) (by omega)
              else
                if h : i < 2829 then
                  checkRangeFast_sound mnti_pe_chk_17 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_18 (by omega) (by omega)
          else
            if h : i < 3295 then
              if h : i < 3044 then
                checkRangeFast_sound mnti_pe_chk_19 (by omega) (by omega)
              else
                if h : i < 3167 then
                  checkRangeFast_sound mnti_pe_chk_20 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_21 (by omega) (by omega)
            else
              if h : i < 3493 then
                if h : i < 3401 then
                  checkRangeFast_sound mnti_pe_chk_22 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_23 (by omega) (by omega)
              else
                if h : i < 3577 then
                  checkRangeFast_sound mnti_pe_chk_24 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_25 (by omega) (by omega)
      else
        if h : i < 4841 then
          if h : i < 4210 then
            if h : i < 3981 then
              if h : i < 3785 then
                checkRangeFast_sound mnti_pe_chk_26 (by omega) (by omega)
              else
                if h : i < 3896 then
                  checkRangeFast_sound mnti_pe_chk_27 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_28 (by omega) (by omega)
            else
              if h : i < 4059 then
                checkRangeFast_sound mnti_pe_chk_29 (by omega) (by omega)
              else
                if h : i < 4133 then
                  checkRangeFast_sound mnti_pe_chk_30 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_31 (by omega) (by omega)
          else
            if h : i < 4497 then
              if h : i < 4315 then
                checkRangeFast_sound mnti_pe_chk_32 (by omega) (by omega)
              else
                if h : i < 4420 then
                  checkRangeFast_sound mnti_pe_chk_33 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_34 (by omega) (by omega)
            else
              if h : i < 4649 then
                if h : i < 4572 then
                  checkRangeFast_sound mnti_pe_chk_35 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_36 (by omega) (by omega)
              else
                if h : i < 4732 then
                  checkRangeFast_sound mnti_pe_chk_37 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_38 (by omega) (by omega)
        else
          if h : i < 5333 then
            if h : i < 5086 then
              if h : i < 4942 then
                checkRangeFast_sound mnti_pe_chk_39 (by omega) (by omega)
              else
                if h : i < 5015 then
                  checkRangeFast_sound mnti_pe_chk_40 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_41 (by omega) (by omega)
            else
              if h : i < 5157 then
                checkRangeFast_sound mnti_pe_chk_42 (by omega) (by omega)
              else
                if h : i < 5241 then
                  checkRangeFast_sound mnti_pe_chk_43 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_44 (by omega) (by omega)
          else
            if h : i < 5568 then
              if h : i < 5424 then
                checkRangeFast_sound mnti_pe_chk_45 (by omega) (by omega)
              else
                if h : i < 5497 then
                  checkRangeFast_sound mnti_pe_chk_46 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_47 (by omega) (by omega)
            else
              if h : i < 5734 then
                if h : i < 5651 then
                  checkRangeFast_sound mnti_pe_chk_48 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_49 (by omega) (by omega)
              else
                if h : i < 5839 then
                  checkRangeFast_sound mnti_pe_chk_50 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_51 (by omega) (by omega)
    else
      if h : i < 8186 then
        if h : i < 7048 then
          if h : i < 6406 then
            if h : i < 6157 then
              if h : i < 5990 then
                checkRangeFast_sound mnti_pe_chk_52 (by omega) (by omega)
              else
                if h : i < 6074 then
                  checkRangeFast_sound mnti_pe_chk_53 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_54 (by omega) (by omega)
            else
              if h : i < 6260 then
                checkRangeFast_sound mnti_pe_chk_55 (by omega) (by omega)
              else
                if h : i < 6333 then
                  checkRangeFast_sound mnti_pe_chk_56 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_57 (by omega) (by omega)
          else
            if h : i < 6667 then
              if h : i < 6501 then
                checkRangeFast_sound mnti_pe_chk_58 (by omega) (by omega)
              else
                if h : i < 6592 then
                  checkRangeFast_sound mnti_pe_chk_59 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_60 (by omega) (by omega)
            else
              if h : i < 6848 then
                if h : i < 6750 then
                  checkRangeFast_sound mnti_pe_chk_61 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_62 (by omega) (by omega)
              else
                if h : i < 6939 then
                  checkRangeFast_sound mnti_pe_chk_63 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_64 (by omega) (by omega)
        else
          if h : i < 7636 then
            if h : i < 7494 then
              if h : i < 7153 then
                checkRangeFast_sound mnti_pe_chk_65 (by omega) (by omega)
              else
                if h : i < 7302 then
                  checkRangeFast_sound mnti_pe_chk_66 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_67 (by omega) (by omega)
            else
              if h : i < 7561 then
                checkRangeFast_sound mnti_pe_chk_68 (by omega) (by omega)
              else
                if h : i < 7602 then
                  checkRangeFast_sound mnti_pe_chk_69 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_70 (by omega) (by omega)
          else
            if h : i < 7740 then
              if h : i < 7666 then
                checkRangeFast_sound mnti_pe_chk_71 (by omega) (by omega)
              else
                if h : i < 7689 then
                  checkRangeFast_sound mnti_pe_chk_72 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_73 (by omega) (by omega)
            else
              if h : i < 7923 then
                if h : i < 7784 then
                  checkRangeFast_sound mnti_pe_chk_74 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_75 (by omega) (by omega)
              else
                if h : i < 8015 then
                  checkRangeFast_sound mnti_pe_chk_76 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_77 (by omega) (by omega)
      else
        if h : i < 10203 then
          if h : i < 9138 then
            if h : i < 8650 then
              if h : i < 8339 then
                checkRangeFast_sound mnti_pe_chk_78 (by omega) (by omega)
              else
                if h : i < 8492 then
                  checkRangeFast_sound mnti_pe_chk_79 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_80 (by omega) (by omega)
            else
              if h : i < 8813 then
                checkRangeFast_sound mnti_pe_chk_81 (by omega) (by omega)
              else
                if h : i < 8977 then
                  checkRangeFast_sound mnti_pe_chk_82 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_83 (by omega) (by omega)
          else
            if h : i < 9625 then
              if h : i < 9298 then
                checkRangeFast_sound mnti_pe_chk_84 (by omega) (by omega)
              else
                if h : i < 9479 then
                  checkRangeFast_sound mnti_pe_chk_85 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_86 (by omega) (by omega)
            else
              if h : i < 9939 then
                if h : i < 9786 then
                  checkRangeFast_sound mnti_pe_chk_87 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_88 (by omega) (by omega)
              else
                if h : i < 10068 then
                  checkRangeFast_sound mnti_pe_chk_89 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_90 (by omega) (by omega)
        else
          if h : i < 10916 then
            if h : i < 10523 then
              if h : i < 10322 then
                checkRangeFast_sound mnti_pe_chk_91 (by omega) (by omega)
              else
                if h : i < 10430 then
                  checkRangeFast_sound mnti_pe_chk_92 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_93 (by omega) (by omega)
            else
              if h : i < 10722 then
                if h : i < 10615 then
                  checkRangeFast_sound mnti_pe_chk_94 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_95 (by omega) (by omega)
              else
                if h : i < 10829 then
                  checkRangeFast_sound mnti_pe_chk_96 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_97 (by omega) (by omega)
          else
            if h : i < 11133 then
              if h : i < 10998 then
                checkRangeFast_sound mnti_pe_chk_98 (by omega) (by omega)
              else
                if h : i < 11069 then
                  checkRangeFast_sound mnti_pe_chk_99 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_100 (by omega) (by omega)
            else
              if h : i < 11317 then
                if h : i < 11230 then
                  checkRangeFast_sound mnti_pe_chk_101 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_102 (by omega) (by omega)
              else
                if h : i < 11410 then
                  checkRangeFast_sound mnti_pe_chk_103 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_104 (by omega) (by omega)
  else
    if h : i < 15582 then
      if h : i < 13419 then
        if h : i < 12460 then
          if h : i < 11922 then
            if h : i < 11668 then
              if h : i < 11541 then
                checkRangeFast_sound mnti_pe_chk_105 (by omega) (by omega)
              else
                if h : i < 11618 then
                  checkRangeFast_sound mnti_pe_chk_106 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_107 (by omega) (by omega)
            else
              if h : i < 11758 then
                checkRangeFast_sound mnti_pe_chk_108 (by omega) (by omega)
              else
                if h : i < 11858 then
                  checkRangeFast_sound mnti_pe_chk_109 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_110 (by omega) (by omega)
          else
            if h : i < 12127 then
              if h : i < 11996 then
                checkRangeFast_sound mnti_pe_chk_111 (by omega) (by omega)
              else
                if h : i < 12055 then
                  checkRangeFast_sound mnti_pe_chk_112 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_113 (by omega) (by omega)
            else
              if h : i < 12339 then
                if h : i < 12185 then
                  checkRangeFast_sound mnti_pe_chk_114 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_115 (by omega) (by omega)
              else
                if h : i < 12399 then
                  checkRangeFast_sound mnti_pe_chk_116 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_117 (by omega) (by omega)
        else
          if h : i < 12917 then
            if h : i < 12658 then
              if h : i < 12527 then
                checkRangeFast_sound mnti_pe_chk_118 (by omega) (by omega)
              else
                if h : i < 12602 then
                  checkRangeFast_sound mnti_pe_chk_119 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_120 (by omega) (by omega)
            else
              if h : i < 12785 then
                checkRangeFast_sound mnti_pe_chk_121 (by omega) (by omega)
              else
                if h : i < 12845 then
                  checkRangeFast_sound mnti_pe_chk_122 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_123 (by omega) (by omega)
          else
            if h : i < 13144 then
              if h : i < 12984 then
                checkRangeFast_sound mnti_pe_chk_124 (by omega) (by omega)
              else
                if h : i < 13050 then
                  checkRangeFast_sound mnti_pe_chk_125 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_126 (by omega) (by omega)
            else
              if h : i < 13266 then
                if h : i < 13205 then
                  checkRangeFast_sound mnti_pe_chk_127 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_128 (by omega) (by omega)
              else
                if h : i < 13341 then
                  checkRangeFast_sound mnti_pe_chk_129 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_130 (by omega) (by omega)
      else
        if h : i < 14426 then
          if h : i < 13857 then
            if h : i < 13641 then
              if h : i < 13501 then
                checkRangeFast_sound mnti_pe_chk_131 (by omega) (by omega)
              else
                if h : i < 13562 then
                  checkRangeFast_sound mnti_pe_chk_132 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_133 (by omega) (by omega)
            else
              if h : i < 13713 then
                checkRangeFast_sound mnti_pe_chk_134 (by omega) (by omega)
              else
                if h : i < 13789 then
                  checkRangeFast_sound mnti_pe_chk_135 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_136 (by omega) (by omega)
          else
            if h : i < 14085 then
              if h : i < 13926 then
                checkRangeFast_sound mnti_pe_chk_137 (by omega) (by omega)
              else
                if h : i < 14008 then
                  checkRangeFast_sound mnti_pe_chk_138 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_139 (by omega) (by omega)
            else
              if h : i < 14252 then
                if h : i < 14162 then
                  checkRangeFast_sound mnti_pe_chk_140 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_141 (by omega) (by omega)
              else
                if h : i < 14341 then
                  checkRangeFast_sound mnti_pe_chk_142 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_143 (by omega) (by omega)
        else
          if h : i < 15139 then
            if h : i < 14733 then
              if h : i < 14505 then
                checkRangeFast_sound mnti_pe_chk_144 (by omega) (by omega)
              else
                if h : i < 14610 then
                  checkRangeFast_sound mnti_pe_chk_145 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_146 (by omega) (by omega)
            else
              if h : i < 14918 then
                checkRangeFast_sound mnti_pe_chk_147 (by omega) (by omega)
              else
                if h : i < 15081 then
                  checkRangeFast_sound mnti_pe_chk_148 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_149 (by omega) (by omega)
          else
            if h : i < 15255 then
              if h : i < 15188 then
                checkRangeFast_sound mnti_pe_chk_150 (by omega) (by omega)
              else
                if h : i < 15223 then
                  checkRangeFast_sound mnti_pe_chk_151 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_152 (by omega) (by omega)
            else
              if h : i < 15340 then
                if h : i < 15289 then
                  checkRangeFast_sound mnti_pe_chk_153 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_154 (by omega) (by omega)
              else
                if h : i < 15445 then
                  checkRangeFast_sound mnti_pe_chk_155 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_156 (by omega) (by omega)
    else
      if h : i < 19222 then
        if h : i < 17332 then
          if h : i < 16551 then
            if h : i < 16052 then
              if h : i < 15713 then
                checkRangeFast_sound mnti_pe_chk_157 (by omega) (by omega)
              else
                if h : i < 15885 then
                  checkRangeFast_sound mnti_pe_chk_158 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_159 (by omega) (by omega)
            else
              if h : i < 16215 then
                checkRangeFast_sound mnti_pe_chk_160 (by omega) (by omega)
              else
                if h : i < 16391 then
                  checkRangeFast_sound mnti_pe_chk_161 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_162 (by omega) (by omega)
          else
            if h : i < 16895 then
              if h : i < 16708 then
                checkRangeFast_sound mnti_pe_chk_163 (by omega) (by omega)
              else
                if h : i < 16804 then
                  checkRangeFast_sound mnti_pe_chk_164 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_165 (by omega) (by omega)
            else
              if h : i < 17115 then
                if h : i < 16985 then
                  checkRangeFast_sound mnti_pe_chk_166 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_167 (by omega) (by omega)
              else
                if h : i < 17263 then
                  checkRangeFast_sound mnti_pe_chk_168 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_169 (by omega) (by omega)
        else
          if h : i < 17814 then
            if h : i < 17448 then
              if h : i < 17378 then
                checkRangeFast_sound mnti_pe_chk_170 (by omega) (by omega)
              else
                if h : i < 17417 then
                  checkRangeFast_sound mnti_pe_chk_171 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_172 (by omega) (by omega)
            else
              if h : i < 17478 then
                checkRangeFast_sound mnti_pe_chk_173 (by omega) (by omega)
              else
                if h : i < 17574 then
                  checkRangeFast_sound mnti_pe_chk_174 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_175 (by omega) (by omega)
          else
            if h : i < 18516 then
              if h : i < 18044 then
                checkRangeFast_sound mnti_pe_chk_176 (by omega) (by omega)
              else
                if h : i < 18320 then
                  checkRangeFast_sound mnti_pe_chk_177 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_178 (by omega) (by omega)
            else
              if h : i < 18863 then
                if h : i < 18688 then
                  checkRangeFast_sound mnti_pe_chk_179 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_180 (by omega) (by omega)
              else
                if h : i < 19069 then
                  checkRangeFast_sound mnti_pe_chk_181 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_182 (by omega) (by omega)
      else
        if h : i < 21005 then
          if h : i < 20040 then
            if h : i < 19565 then
              if h : i < 19294 then
                checkRangeFast_sound mnti_pe_chk_183 (by omega) (by omega)
              else
                if h : i < 19424 then
                  checkRangeFast_sound mnti_pe_chk_184 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_185 (by omega) (by omega)
            else
              if h : i < 19718 then
                checkRangeFast_sound mnti_pe_chk_186 (by omega) (by omega)
              else
                if h : i < 19877 then
                  checkRangeFast_sound mnti_pe_chk_187 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_188 (by omega) (by omega)
          else
            if h : i < 20512 then
              if h : i < 20235 then
                checkRangeFast_sound mnti_pe_chk_189 (by omega) (by omega)
              else
                if h : i < 20381 then
                  checkRangeFast_sound mnti_pe_chk_190 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_191 (by omega) (by omega)
            else
              if h : i < 20749 then
                if h : i < 20623 then
                  checkRangeFast_sound mnti_pe_chk_192 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_193 (by omega) (by omega)
              else
                if h : i < 20849 then
                  checkRangeFast_sound mnti_pe_chk_194 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_195 (by omega) (by omega)
        else
          if h : i < 21646 then
            if h : i < 21317 then
              if h : i < 21185 then
                checkRangeFast_sound mnti_pe_chk_196 (by omega) (by omega)
              else
                if h : i < 21275 then
                  checkRangeFast_sound mnti_pe_chk_197 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_198 (by omega) (by omega)
            else
              if h : i < 21372 then
                if h : i < 21348 then
                  checkRangeFast_sound mnti_pe_chk_199 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_200 (by omega) (by omega)
              else
                if h : i < 21477 then
                  checkRangeFast_sound mnti_pe_chk_201 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_202 (by omega) (by omega)
          else
            if h : i < 22328 then
              if h : i < 21884 then
                checkRangeFast_sound mnti_pe_chk_203 (by omega) (by omega)
              else
                if h : i < 22132 then
                  checkRangeFast_sound mnti_pe_chk_204 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_205 (by omega) (by omega)
            else
              if h : i < 22624 then
                if h : i < 22430 then
                  checkRangeFast_sound mnti_pe_chk_206 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_207 (by omega) (by omega)
              else
                if h : i < 22874 then
                  checkRangeFast_sound mnti_pe_chk_208 (by omega) (by omega)
                else
                  checkRangeFast_sound mnti_pe_chk_209 (by omega) (by omega)

private theorem mnti_node_all : ∀ i < 117050, (mnti_checkNodeAll) i = true := fun i hi =>
  if h : i < 29454 then
    if h : i < 12309 then
      if h : i < 6041 then
        if h : i < 3218 then
          if h : i < 1789 then
            if h : i < 772 then
              checkRangeFast_sound mnti_node_chk_0 (by omega) (by omega)
            else
              if h : i < 1294 then
                checkRangeFast_sound mnti_node_chk_1 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_2 (by omega) (by omega)
          else
            if h : i < 2247 then
              checkRangeFast_sound mnti_node_chk_3 (by omega) (by omega)
            else
              if h : i < 2723 then
                checkRangeFast_sound mnti_node_chk_4 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_5 (by omega) (by omega)
        else
          if h : i < 4648 then
            if h : i < 3732 then
              checkRangeFast_sound mnti_node_chk_6 (by omega) (by omega)
            else
              if h : i < 4190 then
                checkRangeFast_sound mnti_node_chk_7 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_8 (by omega) (by omega)
          else
            if h : i < 5124 then
              checkRangeFast_sound mnti_node_chk_9 (by omega) (by omega)
            else
              if h : i < 5583 then
                checkRangeFast_sound mnti_node_chk_10 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_11 (by omega) (by omega)
      else
        if h : i < 8808 then
          if h : i < 7433 then
            if h : i < 6499 then
              checkRangeFast_sound mnti_node_chk_12 (by omega) (by omega)
            else
              if h : i < 6957 then
                checkRangeFast_sound mnti_node_chk_13 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_14 (by omega) (by omega)
          else
            if h : i < 7892 then
              checkRangeFast_sound mnti_node_chk_15 (by omega) (by omega)
            else
              if h : i < 8350 then
                checkRangeFast_sound mnti_node_chk_16 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_17 (by omega) (by omega)
        else
          if h : i < 10199 then
            if h : i < 9266 then
              checkRangeFast_sound mnti_node_chk_18 (by omega) (by omega)
            else
              if h : i < 9742 then
                checkRangeFast_sound mnti_node_chk_19 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_20 (by omega) (by omega)
          else
            if h : i < 11115 then
              if h : i < 10657 then
                checkRangeFast_sound mnti_node_chk_21 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_22 (by omega) (by omega)
            else
              if h : i < 11591 then
                checkRangeFast_sound mnti_node_chk_23 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_24 (by omega) (by omega)
    else
      if h : i < 19324 then
        if h : i < 15597 then
          if h : i < 14130 then
            if h : i < 12903 then
              checkRangeFast_sound mnti_node_chk_25 (by omega) (by omega)
            else
              if h : i < 13654 then
                checkRangeFast_sound mnti_node_chk_26 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_27 (by omega) (by omega)
          else
            if h : i < 14607 then
              checkRangeFast_sound mnti_node_chk_28 (by omega) (by omega)
            else
              if h : i < 15102 then
                checkRangeFast_sound mnti_node_chk_29 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_30 (by omega) (by omega)
        else
          if h : i < 17931 then
            if h : i < 16248 then
              checkRangeFast_sound mnti_node_chk_31 (by omega) (by omega)
            else
              if h : i < 17473 then
                checkRangeFast_sound mnti_node_chk_32 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_33 (by omega) (by omega)
          else
            if h : i < 18408 then
              checkRangeFast_sound mnti_node_chk_34 (by omega) (by omega)
            else
              if h : i < 18865 then
                checkRangeFast_sound mnti_node_chk_35 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_36 (by omega) (by omega)
      else
        if h : i < 22121 then
          if h : i < 20748 then
            if h : i < 19813 then
              checkRangeFast_sound mnti_node_chk_37 (by omega) (by omega)
            else
              if h : i < 20273 then
                checkRangeFast_sound mnti_node_chk_38 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_39 (by omega) (by omega)
          else
            if h : i < 21206 then
              checkRangeFast_sound mnti_node_chk_40 (by omega) (by omega)
            else
              if h : i < 21663 then
                checkRangeFast_sound mnti_node_chk_41 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_42 (by omega) (by omega)
        else
          if h : i < 23626 then
            if h : i < 22596 then
              checkRangeFast_sound mnti_node_chk_43 (by omega) (by omega)
            else
              if h : i < 23055 then
                checkRangeFast_sound mnti_node_chk_44 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_45 (by omega) (by omega)
          else
            if h : i < 26126 then
              if h : i < 25045 then
                checkRangeFast_sound mnti_node_chk_46 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_47 (by omega) (by omega)
            else
              if h : i < 28761 then
                checkRangeFast_sound mnti_node_chk_48 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_49 (by omega) (by omega)
  else
    if h : i < 59908 then
      if h : i < 42163 then
        if h : i < 35635 then
          if h : i < 31911 then
            if h : i < 30208 then
              checkRangeFast_sound mnti_node_chk_50 (by omega) (by omega)
            else
              if h : i < 30974 then
                checkRangeFast_sound mnti_node_chk_51 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_52 (by omega) (by omega)
          else
            if h : i < 33042 then
              checkRangeFast_sound mnti_node_chk_53 (by omega) (by omega)
            else
              if h : i < 34286 then
                checkRangeFast_sound mnti_node_chk_54 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_55 (by omega) (by omega)
        else
          if h : i < 39865 then
            if h : i < 36819 then
              checkRangeFast_sound mnti_node_chk_56 (by omega) (by omega)
            else
              if h : i < 38194 then
                checkRangeFast_sound mnti_node_chk_57 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_58 (by omega) (by omega)
          else
            if h : i < 40655 then
              checkRangeFast_sound mnti_node_chk_59 (by omega) (by omega)
            else
              if h : i < 41409 then
                checkRangeFast_sound mnti_node_chk_60 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_61 (by omega) (by omega)
      else
        if h : i < 51233 then
          if h : i < 47026 then
            if h : i < 42916 then
              checkRangeFast_sound mnti_node_chk_62 (by omega) (by omega)
            else
              if h : i < 44609 then
                checkRangeFast_sound mnti_node_chk_63 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_64 (by omega) (by omega)
          else
            if h : i < 48310 then
              checkRangeFast_sound mnti_node_chk_65 (by omega) (by omega)
            else
              if h : i < 49137 then
                checkRangeFast_sound mnti_node_chk_66 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_67 (by omega) (by omega)
        else
          if h : i < 53529 then
            if h : i < 52004 then
              checkRangeFast_sound mnti_node_chk_68 (by omega) (by omega)
            else
              if h : i < 52775 then
                checkRangeFast_sound mnti_node_chk_69 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_70 (by omega) (by omega)
          else
            if h : i < 55617 then
              if h : i < 54282 then
                checkRangeFast_sound mnti_node_chk_71 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_72 (by omega) (by omega)
            else
              if h : i < 58067 then
                checkRangeFast_sound mnti_node_chk_73 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_74 (by omega) (by omega)
    else
      if h : i < 82240 then
        if h : i < 68045 then
          if h : i < 63578 then
            if h : i < 60560 then
              checkRangeFast_sound mnti_node_chk_75 (by omega) (by omega)
            else
              if h : i < 62643 then
                checkRangeFast_sound mnti_node_chk_76 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_77 (by omega) (by omega)
          else
            if h : i < 64447 then
              checkRangeFast_sound mnti_node_chk_78 (by omega) (by omega)
            else
              if h : i < 65961 then
                checkRangeFast_sound mnti_node_chk_79 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_80 (by omega) (by omega)
        else
          if h : i < 73304 then
            if h : i < 70438 then
              checkRangeFast_sound mnti_node_chk_81 (by omega) (by omega)
            else
              if h : i < 72022 then
                checkRangeFast_sound mnti_node_chk_82 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_83 (by omega) (by omega)
          else
            if h : i < 76291 then
              checkRangeFast_sound mnti_node_chk_84 (by omega) (by omega)
            else
              if h : i < 79278 then
                checkRangeFast_sound mnti_node_chk_85 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_86 (by omega) (by omega)
      else
        if h : i < 97642 then
          if h : i < 89512 then
            if h : i < 85226 then
              checkRangeFast_sound mnti_node_chk_87 (by omega) (by omega)
            else
              if h : i < 86526 then
                checkRangeFast_sound mnti_node_chk_88 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_89 (by omega) (by omega)
          else
            if h : i < 92498 then
              checkRangeFast_sound mnti_node_chk_90 (by omega) (by omega)
            else
              if h : i < 95460 then
                checkRangeFast_sound mnti_node_chk_91 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_92 (by omega) (by omega)
        else
          if h : i < 105697 then
            if h : i < 99749 then
              checkRangeFast_sound mnti_node_chk_93 (by omega) (by omega)
            else
              if h : i < 102735 then
                checkRangeFast_sound mnti_node_chk_94 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_95 (by omega) (by omega)
          else
            if h : i < 111080 then
              if h : i < 108683 then
                checkRangeFast_sound mnti_node_chk_96 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_97 (by omega) (by omega)
            else
              if h : i < 114065 then
                checkRangeFast_sound mnti_node_chk_98 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_node_chk_99 (by omega) (by omega)

private theorem mnti_vext_all : ∀ i < 65589, (checkVExtAt mnti_Ns 96 mnti_vecs mnti_extTbl mnti_outPoolsI mnti_vExt) i = true := fun i hi =>
  if h : i < 30308 then
    if h : i < 14099 then
      if h : i < 7131 then
        if h : i < 3425 then
          if h : i < 1413 then
            if h : i < 531 then
              checkRangeFast_sound mnti_vext_chk_0 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_vext_chk_1 (by omega) (by omega)
          else
            if h : i < 2188 then
              checkRangeFast_sound mnti_vext_chk_2 (by omega) (by omega)
            else
              if h : i < 2897 then
                checkRangeFast_sound mnti_vext_chk_3 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_4 (by omega) (by omega)
        else
          if h : i < 5212 then
            if h : i < 3914 then
              checkRangeFast_sound mnti_vext_chk_5 (by omega) (by omega)
            else
              if h : i < 4503 then
                checkRangeFast_sound mnti_vext_chk_6 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_7 (by omega) (by omega)
          else
            if h : i < 5974 then
              checkRangeFast_sound mnti_vext_chk_8 (by omega) (by omega)
            else
              if h : i < 6568 then
                checkRangeFast_sound mnti_vext_chk_9 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_10 (by omega) (by omega)
      else
        if h : i < 10492 then
          if h : i < 8367 then
            if h : i < 7863 then
              checkRangeFast_sound mnti_vext_chk_11 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_vext_chk_12 (by omega) (by omega)
          else
            if h : i < 9024 then
              checkRangeFast_sound mnti_vext_chk_13 (by omega) (by omega)
            else
              if h : i < 9794 then
                checkRangeFast_sound mnti_vext_chk_14 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_15 (by omega) (by omega)
        else
          if h : i < 12503 then
            if h : i < 11362 then
              checkRangeFast_sound mnti_vext_chk_16 (by omega) (by omega)
            else
              if h : i < 11909 then
                checkRangeFast_sound mnti_vext_chk_17 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_18 (by omega) (by omega)
          else
            if h : i < 13216 then
              checkRangeFast_sound mnti_vext_chk_19 (by omega) (by omega)
            else
              if h : i < 13621 then
                checkRangeFast_sound mnti_vext_chk_20 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_21 (by omega) (by omega)
    else
      if h : i < 22233 then
        if h : i < 17165 then
          if h : i < 15268 then
            if h : i < 14714 then
              checkRangeFast_sound mnti_vext_chk_22 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_vext_chk_23 (by omega) (by omega)
          else
            if h : i < 15939 then
              checkRangeFast_sound mnti_vext_chk_24 (by omega) (by omega)
            else
              if h : i < 16578 then
                checkRangeFast_sound mnti_vext_chk_25 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_26 (by omega) (by omega)
        else
          if h : i < 19753 then
            if h : i < 17775 then
              checkRangeFast_sound mnti_vext_chk_27 (by omega) (by omega)
            else
              if h : i < 18762 then
                checkRangeFast_sound mnti_vext_chk_28 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_29 (by omega) (by omega)
          else
            if h : i < 20744 then
              checkRangeFast_sound mnti_vext_chk_30 (by omega) (by omega)
            else
              if h : i < 21558 then
                checkRangeFast_sound mnti_vext_chk_31 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_32 (by omega) (by omega)
      else
        if h : i < 25939 then
          if h : i < 23877 then
            if h : i < 23069 then
              checkRangeFast_sound mnti_vext_chk_33 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_vext_chk_34 (by omega) (by omega)
          else
            if h : i < 24640 then
              checkRangeFast_sound mnti_vext_chk_35 (by omega) (by omega)
            else
              if h : i < 25249 then
                checkRangeFast_sound mnti_vext_chk_36 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_37 (by omega) (by omega)
        else
          if h : i < 28129 then
            if h : i < 26693 then
              checkRangeFast_sound mnti_vext_chk_38 (by omega) (by omega)
            else
              if h : i < 27317 then
                checkRangeFast_sound mnti_vext_chk_39 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_40 (by omega) (by omega)
          else
            if h : i < 28833 then
              checkRangeFast_sound mnti_vext_chk_41 (by omega) (by omega)
            else
              if h : i < 29495 then
                checkRangeFast_sound mnti_vext_chk_42 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_43 (by omega) (by omega)
  else
    if h : i < 47197 then
      if h : i < 38172 then
        if h : i < 33843 then
          if h : i < 31519 then
            if h : i < 30927 then
              checkRangeFast_sound mnti_vext_chk_44 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_vext_chk_45 (by omega) (by omega)
          else
            if h : i < 32280 then
              checkRangeFast_sound mnti_vext_chk_46 (by omega) (by omega)
            else
              if h : i < 33102 then
                checkRangeFast_sound mnti_vext_chk_47 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_48 (by omega) (by omega)
        else
          if h : i < 35832 then
            if h : i < 34658 then
              checkRangeFast_sound mnti_vext_chk_49 (by omega) (by omega)
            else
              if h : i < 35179 then
                checkRangeFast_sound mnti_vext_chk_50 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_51 (by omega) (by omega)
          else
            if h : i < 36594 then
              checkRangeFast_sound mnti_vext_chk_52 (by omega) (by omega)
            else
              if h : i < 37469 then
                checkRangeFast_sound mnti_vext_chk_53 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_54 (by omega) (by omega)
      else
        if h : i < 41962 then
          if h : i < 39686 then
            if h : i < 38955 then
              checkRangeFast_sound mnti_vext_chk_55 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_vext_chk_56 (by omega) (by omega)
          else
            if h : i < 40386 then
              checkRangeFast_sound mnti_vext_chk_57 (by omega) (by omega)
            else
              if h : i < 41221 then
                checkRangeFast_sound mnti_vext_chk_58 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_59 (by omega) (by omega)
        else
          if h : i < 44227 then
            if h : i < 42767 then
              checkRangeFast_sound mnti_vext_chk_60 (by omega) (by omega)
            else
              if h : i < 43473 then
                checkRangeFast_sound mnti_vext_chk_61 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_62 (by omega) (by omega)
          else
            if h : i < 45216 then
              checkRangeFast_sound mnti_vext_chk_63 (by omega) (by omega)
            else
              if h : i < 46207 then
                checkRangeFast_sound mnti_vext_chk_64 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_65 (by omega) (by omega)
    else
      if h : i < 56272 then
        if h : i < 51076 then
          if h : i < 48813 then
            if h : i < 47971 then
              checkRangeFast_sound mnti_vext_chk_66 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_vext_chk_67 (by omega) (by omega)
          else
            if h : i < 49554 then
              checkRangeFast_sound mnti_vext_chk_68 (by omega) (by omega)
            else
              if h : i < 50349 then
                checkRangeFast_sound mnti_vext_chk_69 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_70 (by omega) (by omega)
        else
          if h : i < 53891 then
            if h : i < 52013 then
              checkRangeFast_sound mnti_vext_chk_71 (by omega) (by omega)
            else
              if h : i < 53003 then
                checkRangeFast_sound mnti_vext_chk_72 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_73 (by omega) (by omega)
          else
            if h : i < 54688 then
              checkRangeFast_sound mnti_vext_chk_74 (by omega) (by omega)
            else
              if h : i < 55417 then
                checkRangeFast_sound mnti_vext_chk_75 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_76 (by omega) (by omega)
      else
        if h : i < 60336 then
          if h : i < 57995 then
            if h : i < 57107 then
              checkRangeFast_sound mnti_vext_chk_77 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_vext_chk_78 (by omega) (by omega)
          else
            if h : i < 58795 then
              checkRangeFast_sound mnti_vext_chk_79 (by omega) (by omega)
            else
              if h : i < 59601 then
                checkRangeFast_sound mnti_vext_chk_80 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_81 (by omega) (by omega)
        else
          if h : i < 63045 then
            if h : i < 61084 then
              checkRangeFast_sound mnti_vext_chk_82 (by omega) (by omega)
            else
              if h : i < 62055 then
                checkRangeFast_sound mnti_vext_chk_83 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_84 (by omega) (by omega)
          else
            if h : i < 63934 then
              checkRangeFast_sound mnti_vext_chk_85 (by omega) (by omega)
            else
              if h : i < 64745 then
                checkRangeFast_sound mnti_vext_chk_86 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_vext_chk_87 (by omega) (by omega)

private theorem mnti_eo6_all : ∀ i < 1840, (mnti_checkExtO6At) i = true := fun i hi =>
  if h : i < 852 then
    if h : i < 426 then
      if h : i < 142 then
        checkRangeFast_sound mnti_eo6_chk_0 (by omega) (by omega)
      else
        if h : i < 284 then
          checkRangeFast_sound mnti_eo6_chk_1 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_eo6_chk_2 (by omega) (by omega)
    else
      if h : i < 568 then
        checkRangeFast_sound mnti_eo6_chk_3 (by omega) (by omega)
      else
        if h : i < 710 then
          checkRangeFast_sound mnti_eo6_chk_4 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_eo6_chk_5 (by omega) (by omega)
  else
    if h : i < 1276 then
      if h : i < 994 then
        checkRangeFast_sound mnti_eo6_chk_6 (by omega) (by omega)
      else
        if h : i < 1135 then
          checkRangeFast_sound mnti_eo6_chk_7 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_eo6_chk_8 (by omega) (by omega)
    else
      if h : i < 1558 then
        if h : i < 1417 then
          checkRangeFast_sound mnti_eo6_chk_9 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_eo6_chk_10 (by omega) (by omega)
      else
        if h : i < 1699 then
          checkRangeFast_sound mnti_eo6_chk_11 (by omega) (by omega)
        else
          if h : i < 1746 then
            checkRangeFast_sound mnti_eo6_chk_12a (by omega) (by omega)
          else if h : i < 1793 then
            checkRangeFast_sound mnti_eo6_chk_12b (by omega) (by omega)
          else
            checkRangeFast_sound mnti_eo6_chk_12c (by omega) (by omega)

private theorem mnti_phA_all : ∀ i < 1449, (mnti_checkPhAAt) i = true := fun i hi =>
  if h : i < 725 then
    if h : i < 363 then
      if h : i < 182 then
        checkRangeFast_sound mnti_phA_chk_0 (by omega) (by omega)
      else
        checkRangeFast_sound mnti_phA_chk_1 (by omega) (by omega)
    else
      if h : i < 544 then
        checkRangeFast_sound mnti_phA_chk_2 (by omega) (by omega)
      else if h : i < 589 then
        checkRangeFast_sound mnti_phA_chk_3a (by omega) (by omega)
      else if h : i < 634 then
        checkRangeFast_sound mnti_phA_chk_3b (by omega) (by omega)
      else if h : i < 679 then
        checkRangeFast_sound mnti_phA_chk_3c (by omega) (by omega)
      else
        checkRangeFast_sound mnti_phA_chk_3d (by omega) (by omega)
  else
    if h : i < 1087 then
      if h : i < 906 then
        if h : i < 770 then
          checkRangeFast_sound mnti_phA_chk_4a (by omega) (by omega)
        else if h : i < 815 then
          checkRangeFast_sound mnti_phA_chk_4b (by omega) (by omega)
        else if h : i < 860 then
          checkRangeFast_sound mnti_phA_chk_4c (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phA_chk_4d (by omega) (by omega)
      else
        if h : i < 951 then
          checkRangeFast_sound mnti_phA_chk_5a (by omega) (by omega)
        else if h : i < 996 then
          checkRangeFast_sound mnti_phA_chk_5b (by omega) (by omega)
        else if h : i < 1041 then
          checkRangeFast_sound mnti_phA_chk_5c (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phA_chk_5d (by omega) (by omega)
    else
      if h : i < 1268 then
        if h : i < 1132 then
          checkRangeFast_sound mnti_phA_chk_6a (by omega) (by omega)
        else if h : i < 1177 then
          checkRangeFast_sound mnti_phA_chk_6b (by omega) (by omega)
        else if h : i < 1222 then
          checkRangeFast_sound mnti_phA_chk_6c (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phA_chk_6d (by omega) (by omega)
      else
        if h : i < 1313 then
          checkRangeFast_sound mnti_phA_chk_7a (by omega) (by omega)
        else if h : i < 1358 then
          checkRangeFast_sound mnti_phA_chk_7b (by omega) (by omega)
        else if h : i < 1403 then
          checkRangeFast_sound mnti_phA_chk_7c (by omega) (by omega)
        else
          checkRangeFast_sound mnti_phA_chk_7d (by omega) (by omega)

private theorem mnti_phBR0_all : ∀ i < 162, (mnti_checkPhBR0At) i = true := fun i hi =>
  if h : i < 82 then
    if h : i < 41 then
      checkRangeFast_sound mnti_phBR0_chk_0 (by omega) (by omega)
    else
      checkRangeFast_sound mnti_phBR0_chk_1 (by omega) (by omega)
  else
    if h : i < 122 then
      checkRangeFast_sound mnti_phBR0_chk_2 (by omega) (by omega)
    else
      checkRangeFast_sound mnti_phBR0_chk_3 (by omega) (by omega)

private theorem mnti_phBRun_all : ∀ i < 4427, (mnti_checkPhBRunAt) i = true := fun i hi =>
  if h : i < 2220 then
    if h : i < 1110 then
      if h : i < 518 then
        if h : i < 222 then
          if h : i < 74 then
            checkRangeFast_sound mnti_phBRun_chk_0 (by omega) (by omega)
          else
            if h : i < 148 then
              checkRangeFast_sound mnti_phBRun_chk_1 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_2 (by omega) (by omega)
        else
          if h : i < 370 then
            if h : i < 296 then
              checkRangeFast_sound mnti_phBRun_chk_3 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_4 (by omega) (by omega)
          else
            if h : i < 444 then
              checkRangeFast_sound mnti_phBRun_chk_5 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_6 (by omega) (by omega)
      else
        if h : i < 814 then
          if h : i < 666 then
            if h : i < 592 then
              checkRangeFast_sound mnti_phBRun_chk_7 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_8 (by omega) (by omega)
          else
            if h : i < 740 then
              checkRangeFast_sound mnti_phBRun_chk_9 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_10 (by omega) (by omega)
        else
          if h : i < 962 then
            if h : i < 888 then
              checkRangeFast_sound mnti_phBRun_chk_11 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_12 (by omega) (by omega)
          else
            if h : i < 1036 then
              checkRangeFast_sound mnti_phBRun_chk_13 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_14 (by omega) (by omega)
    else
      if h : i < 1628 then
        if h : i < 1332 then
          if h : i < 1184 then
            checkRangeFast_sound mnti_phBRun_chk_15 (by omega) (by omega)
          else
            if h : i < 1258 then
              checkRangeFast_sound mnti_phBRun_chk_16 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_17 (by omega) (by omega)
        else
          if h : i < 1480 then
            if h : i < 1406 then
              checkRangeFast_sound mnti_phBRun_chk_18 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_19 (by omega) (by omega)
          else
            if h : i < 1554 then
              checkRangeFast_sound mnti_phBRun_chk_20 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_21 (by omega) (by omega)
      else
        if h : i < 1924 then
          if h : i < 1776 then
            if h : i < 1702 then
              checkRangeFast_sound mnti_phBRun_chk_22 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_23 (by omega) (by omega)
          else
            if h : i < 1850 then
              checkRangeFast_sound mnti_phBRun_chk_24 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_25 (by omega) (by omega)
        else
          if h : i < 2072 then
            if h : i < 1998 then
              checkRangeFast_sound mnti_phBRun_chk_26 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_27 (by omega) (by omega)
          else
            if h : i < 2146 then
              checkRangeFast_sound mnti_phBRun_chk_28 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_29 (by omega) (by omega)
  else
    if h : i < 3330 then
      if h : i < 2738 then
        if h : i < 2442 then
          if h : i < 2294 then
            checkRangeFast_sound mnti_phBRun_chk_30 (by omega) (by omega)
          else
            if h : i < 2368 then
              checkRangeFast_sound mnti_phBRun_chk_31 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_32 (by omega) (by omega)
        else
          if h : i < 2590 then
            if h : i < 2516 then
              checkRangeFast_sound mnti_phBRun_chk_33 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_34 (by omega) (by omega)
          else
            if h : i < 2664 then
              checkRangeFast_sound mnti_phBRun_chk_35 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_36 (by omega) (by omega)
      else
        if h : i < 3034 then
          if h : i < 2886 then
            if h : i < 2812 then
              checkRangeFast_sound mnti_phBRun_chk_37 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_38 (by omega) (by omega)
          else
            if h : i < 2960 then
              checkRangeFast_sound mnti_phBRun_chk_39 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_40 (by omega) (by omega)
        else
          if h : i < 3182 then
            if h : i < 3108 then
              checkRangeFast_sound mnti_phBRun_chk_41 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_42 (by omega) (by omega)
          else
            if h : i < 3256 then
              checkRangeFast_sound mnti_phBRun_chk_43 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_44 (by omega) (by omega)
    else
      if h : i < 3843 then
        if h : i < 3551 then
          if h : i < 3404 then
            checkRangeFast_sound mnti_phBRun_chk_45 (by omega) (by omega)
          else
            if h : i < 3478 then
              checkRangeFast_sound mnti_phBRun_chk_46 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_47 (by omega) (by omega)
        else
          if h : i < 3697 then
            if h : i < 3624 then
              checkRangeFast_sound mnti_phBRun_chk_48 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_49 (by omega) (by omega)
          else
            if h : i < 3770 then
              checkRangeFast_sound mnti_phBRun_chk_50 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_51 (by omega) (by omega)
      else
        if h : i < 4135 then
          if h : i < 3989 then
            if h : i < 3916 then
              checkRangeFast_sound mnti_phBRun_chk_52 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_53 (by omega) (by omega)
          else
            if h : i < 4062 then
              checkRangeFast_sound mnti_phBRun_chk_54 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_55 (by omega) (by omega)
        else
          if h : i < 4281 then
            if h : i < 4208 then
              checkRangeFast_sound mnti_phBRun_chk_56 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_57 (by omega) (by omega)
          else
            if h : i < 4354 then
              checkRangeFast_sound mnti_phBRun_chk_58 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_phBRun_chk_59 (by omega) (by omega)

private theorem mnti_meta_all : ∀ i < 11705, (mnti_checkMetaOne) i = true := fun i hi =>
  if h : i < 5855 then
    if h : i < 2735 then
      if h : i < 1173 then
        if h : i < 391 then
          checkRangeFast_sound mnti_meta_chk_0 (by omega) (by omega)
        else
          if h : i < 782 then
            checkRangeFast_sound mnti_meta_chk_1 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_2 (by omega) (by omega)
      else
        if h : i < 1955 then
          if h : i < 1564 then
            checkRangeFast_sound mnti_meta_chk_3 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_4 (by omega) (by omega)
        else
          if h : i < 2345 then
            checkRangeFast_sound mnti_meta_chk_5 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_6 (by omega) (by omega)
    else
      if h : i < 4295 then
        if h : i < 3515 then
          if h : i < 3125 then
            checkRangeFast_sound mnti_meta_chk_7 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_8 (by omega) (by omega)
        else
          if h : i < 3905 then
            checkRangeFast_sound mnti_meta_chk_9 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_10 (by omega) (by omega)
      else
        if h : i < 5075 then
          if h : i < 4685 then
            checkRangeFast_sound mnti_meta_chk_11 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_12 (by omega) (by omega)
        else
          if h : i < 5465 then
            checkRangeFast_sound mnti_meta_chk_13 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_14 (by omega) (by omega)
  else
    if h : i < 8585 then
      if h : i < 7025 then
        if h : i < 6245 then
          checkRangeFast_sound mnti_meta_chk_15 (by omega) (by omega)
        else
          if h : i < 6635 then
            checkRangeFast_sound mnti_meta_chk_16 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_17 (by omega) (by omega)
      else
        if h : i < 7805 then
          if h : i < 7415 then
            checkRangeFast_sound mnti_meta_chk_18 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_19 (by omega) (by omega)
        else
          if h : i < 8195 then
            checkRangeFast_sound mnti_meta_chk_20 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_21 (by omega) (by omega)
    else
      if h : i < 10145 then
        if h : i < 9365 then
          if h : i < 8975 then
            checkRangeFast_sound mnti_meta_chk_22 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_23 (by omega) (by omega)
        else
          if h : i < 9755 then
            checkRangeFast_sound mnti_meta_chk_24 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_25 (by omega) (by omega)
      else
        if h : i < 10925 then
          if h : i < 10535 then
            checkRangeFast_sound mnti_meta_chk_26 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_27 (by omega) (by omega)
        else
          if h : i < 11315 then
            checkRangeFast_sound mnti_meta_chk_28 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_meta_chk_29 (by omega) (by omega)

private theorem mnti_tgt_all : ∀ i < 11705, (mnti_checkTgtOne) i = true := fun i hi =>
  if h : i < 5465 then
    if h : i < 2343 then
      if h : i < 781 then
        checkRangeFast_sound mnti_tgt_chk_0 (by omega) (by omega)
      else
        if h : i < 1562 then
          checkRangeFast_sound mnti_tgt_chk_1 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_tgt_chk_2 (by omega) (by omega)
    else
      if h : i < 3905 then
        if h : i < 3124 then
          checkRangeFast_sound mnti_tgt_chk_3 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_tgt_chk_4 (by omega) (by omega)
      else
        if h : i < 4685 then
          checkRangeFast_sound mnti_tgt_chk_5 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_tgt_chk_6 (by omega) (by omega)
  else
    if h : i < 8585 then
      if h : i < 7025 then
        if h : i < 6245 then
          checkRangeFast_sound mnti_tgt_chk_7 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_tgt_chk_8 (by omega) (by omega)
      else
        if h : i < 7805 then
          checkRangeFast_sound mnti_tgt_chk_9 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_tgt_chk_10 (by omega) (by omega)
    else
      if h : i < 10145 then
        if h : i < 9365 then
          checkRangeFast_sound mnti_tgt_chk_11 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_tgt_chk_12 (by omega) (by omega)
      else
        if h : i < 10925 then
          checkRangeFast_sound mnti_tgt_chk_13 (by omega) (by omega)
        else
          checkRangeFast_sound mnti_tgt_chk_14 (by omega) (by omega)

private theorem mnti_edge_all : ∀ i < 4534, (mnti_checkEdgeOne) i = true := fun i hi =>
  if h : i < 2277 then
    if h : i < 1089 then
      if h : i < 495 then
        if h : i < 198 then
          if h : i < 99 then
            checkRangeFast_sound mnti_edge_chk_0 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_edge_chk_1 (by omega) (by omega)
        else
          if h : i < 297 then
            if h : i < 223 then
              checkRangeFast_sound mnti_edge_chk_2a (by omega) (by omega)
            else if h : i < 248 then
              if h : i < 225 then
                checkRangeFast_sound mnti_edge_chk_2b1 (by omega) (by omega)
              else if h : i < 227 then
                checkRangeFast_sound mnti_edge_chk_2b2 (by omega) (by omega)
              else if h : i < 229 then
                checkRangeFast_sound mnti_edge_chk_2b3 (by omega) (by omega)
              else if h : i < 231 then
                checkRangeFast_sound mnti_edge_chk_2b4 (by omega) (by omega)
              else if h : i < 233 then
                checkRangeFast_sound mnti_edge_chk_2b5 (by omega) (by omega)
              else
                checkRangeFast_sound mnti_edge_chk_2b6 (by omega) (by omega)
            else if h : i < 273 then
              checkRangeFast_sound mnti_edge_chk_2c (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_2d (by omega) (by omega)
          else
            if h : i < 396 then
              checkRangeFast_sound mnti_edge_chk_3 (by omega) (by omega)
            else
              if h : i < 421 then
                checkRangeFast_sound mnti_edge_chk_4a (by omega) (by omega)
              else if h : i < 446 then
                checkRangeFast_sound mnti_edge_chk_4b (by omega) (by omega)
              else if h : i < 471 then
                checkRangeFast_sound mnti_edge_chk_4c (by omega) (by omega)
              else
                checkRangeFast_sound mnti_edge_chk_4d (by omega) (by omega)
      else
        if h : i < 792 then
          if h : i < 594 then
            checkRangeFast_sound mnti_edge_chk_5 (by omega) (by omega)
          else
            if h : i < 693 then
              checkRangeFast_sound mnti_edge_chk_6 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_7 (by omega) (by omega)
        else
          if h : i < 891 then
            checkRangeFast_sound mnti_edge_chk_8 (by omega) (by omega)
          else
            if h : i < 990 then
              checkRangeFast_sound mnti_edge_chk_9 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_10 (by omega) (by omega)
    else
      if h : i < 1683 then
        if h : i < 1386 then
          if h : i < 1188 then
            checkRangeFast_sound mnti_edge_chk_11 (by omega) (by omega)
          else
            if h : i < 1287 then
              checkRangeFast_sound mnti_edge_chk_12 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_13 (by omega) (by omega)
        else
          if h : i < 1485 then
            checkRangeFast_sound mnti_edge_chk_14 (by omega) (by omega)
          else
            if h : i < 1584 then
              checkRangeFast_sound mnti_edge_chk_15 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_16 (by omega) (by omega)
      else
        if h : i < 1980 then
          if h : i < 1782 then
            checkRangeFast_sound mnti_edge_chk_17 (by omega) (by omega)
          else
            if h : i < 1881 then
              checkRangeFast_sound mnti_edge_chk_18 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_19 (by omega) (by omega)
        else
          if h : i < 2079 then
            checkRangeFast_sound mnti_edge_chk_20 (by omega) (by omega)
          else
            if h : i < 2178 then
              checkRangeFast_sound mnti_edge_chk_21 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_22 (by omega) (by omega)
  else
    if h : i < 3358 then
      if h : i < 2770 then
        if h : i < 2475 then
          if h : i < 2376 then
            checkRangeFast_sound mnti_edge_chk_23 (by omega) (by omega)
          else
            checkRangeFast_sound mnti_edge_chk_24 (by omega) (by omega)
        else
          if h : i < 2574 then
            checkRangeFast_sound mnti_edge_chk_25 (by omega) (by omega)
          else
            if h : i < 2672 then
              checkRangeFast_sound mnti_edge_chk_26 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_27 (by omega) (by omega)
      else
        if h : i < 3064 then
          if h : i < 2868 then
            checkRangeFast_sound mnti_edge_chk_28 (by omega) (by omega)
          else
            if h : i < 2966 then
              checkRangeFast_sound mnti_edge_chk_29 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_30 (by omega) (by omega)
        else
          if h : i < 3162 then
            checkRangeFast_sound mnti_edge_chk_31 (by omega) (by omega)
          else
            if h : i < 3260 then
              checkRangeFast_sound mnti_edge_chk_32 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_33 (by omega) (by omega)
    else
      if h : i < 3946 then
        if h : i < 3652 then
          if h : i < 3456 then
            checkRangeFast_sound mnti_edge_chk_34 (by omega) (by omega)
          else
            if h : i < 3554 then
              checkRangeFast_sound mnti_edge_chk_35 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_36 (by omega) (by omega)
        else
          if h : i < 3750 then
            checkRangeFast_sound mnti_edge_chk_37 (by omega) (by omega)
          else
            if h : i < 3848 then
              checkRangeFast_sound mnti_edge_chk_38 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_39 (by omega) (by omega)
      else
        if h : i < 4240 then
          if h : i < 4044 then
            checkRangeFast_sound mnti_edge_chk_40 (by omega) (by omega)
          else
            if h : i < 4142 then
              checkRangeFast_sound mnti_edge_chk_41 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_42 (by omega) (by omega)
        else
          if h : i < 4338 then
            checkRangeFast_sound mnti_edge_chk_43 (by omega) (by omega)
          else
            if h : i < 4436 then
              checkRangeFast_sound mnti_edge_chk_44 (by omega) (by omega)
            else
              checkRangeFast_sound mnti_edge_chk_45 (by omega) (by omega)

theorem mnti_closedOK (iid : Nat) : (mnti_table iid).closedOK = true := by
  unfold mnti_table mnti_nodePool
  apply mkFixTableV2_closedOK mnti_vecs0 mnti_pools0 mnti_stbl_all mnti_vst_all mnti_pe_all
  intro g1 hg1
  have hc : mnti_clusterOf iid < mnti_K := Nat.mod_lt _ (by decide)
  have hidx : mnti_clusterOf iid * mnti_NG + g1 < mnti_K * mnti_NG := by
    have h1 : (mnti_clusterOf iid + 1) * mnti_NG ≤ mnti_K * mnti_NG := Nat.mul_le_mul_right mnti_NG hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hn := mnti_node_all (mnti_clusterOf iid * mnti_NG + g1) hidx
  unfold mnti_checkNodeAll at hn
  have hdiv : (mnti_clusterOf iid * mnti_NG + g1) / mnti_NG = mnti_clusterOf iid := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < mnti_NG), Nat.div_eq_of_lt hg1, Nat.add_zero]
  have hmod : (mnti_clusterOf iid * mnti_NG + g1) % mnti_NG = g1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg1]
  simpa only [hdiv, hmod] using hn

private lemma mnti_rawCode_inj {p1 p2 l1 l2 r1 r2 : Nat} {i1 i2 f1 f2 : Bool} {s1 s2 : FrozenState}
    (hl1 : l1 ≤ 22) (hl2 : l2 ≤ 22) (hr1 : r1 ≤ 22) (hr2 : r2 ≤ 22)
    (h31 : s1.prevPrev ≠ .st3 ∧ s1.prev ≠ .st3) (h32 : s2.prevPrev ≠ .st3 ∧ s2.prev ≠ .st3)
    (hz1 : s1.rClosed = 0 ∧ s1.rTele = 0 ∧ s1.has60 = false ∧ s1.age = 0 ∧ s1.atR.val = 0)
    (hz2 : s2.rClosed = 0 ∧ s2.rTele = 0 ∧ s2.has60 = false ∧ s2.age = 0 ∧ s2.atR.val = 0)
    (heq : mnti_rawCode p1 i1 f1 l1 r1 s1 = mnti_rawCode p2 i2 f2 l2 r2 s2) :
    p1 = p2 ∧ i1 = i2 ∧ f1 = f2 ∧ l1 = l2 ∧ r1 = r2 ∧ s1 = s2 := by
  unfold mnti_rawCode at heq
  have h1 := colIdx5_lt h31.1; have h2 := colIdx5_lt h32.1
  have h3 := colIdx5_lt h31.2; have h4 := colIdx5_lt h32.2
  have hox1 := s1.inOneX.isLt; have hox2 := s2.inOneX.isLt
  set bi1 : Nat := if i1 then 1 else 0; have hbi1 : bi1 < 2 := by dsimp [bi1]; cases i1 <;> decide
  set bi2 : Nat := if i2 then 1 else 0; have hbi2 : bi2 < 2 := by dsimp [bi2]; cases i2 <;> decide
  set bf1 : Nat := if f1 then 1 else 0; have hbf1 : bf1 < 2 := by dsimp [bf1]; cases f1 <;> decide
  set bf2 : Nat := if f2 then 1 else 0; have hbf2 : bf2 < 2 := by dsimp [bf2]; cases f2 <;> decide
  set bm1 : Nat := if s1.merged then 1 else 0; have hbm1 : bm1 < 2 := by dsimp [bm1]; cases s1.merged <;> decide
  set bm2 : Nat := if s2.merged then 1 else 0; have hbm2 : bm2 < 2 := by dsimp [bm2]; cases s2.merged <;> decide
  set br1 : Nat := if s1.reqNext then 1 else 0; have hbr1 : br1 < 2 := by dsimp [br1]; cases s1.reqNext <;> decide
  set br2 : Nat := if s2.reqNext then 1 else 0; have hbr2 : br2 < 2 := by dsimp [br2]; cases s2.reqNext <;> decide
  set bl1 : Nat := if s1.leftBusy then 1 else 0; have hbl1 : bl1 < 2 := by dsimp [bl1]; cases s1.leftBusy <;> decide
  set bl2 : Nat := if s2.leftBusy then 1 else 0; have hbl2 : bl2 < 2 := by dsimp [bl2]; cases s2.leftBusy <;> decide
  have hp : p1 = p2 := by omega
  have hi : bi1 = bi2 := by omega
  have hf : bf1 = bf2 := by omega
  have hl : l1 = l2 := by omega
  have hr : r1 = r2 := by omega
  have hpp := colIdx5_inj h31.1 h32.1 (show colIdx5 s1.prevPrev = colIdx5 s2.prevPrev by omega)
  have hpv := colIdx5_inj h31.2 h32.2 (show colIdx5 s1.prev = colIdx5 s2.prev by omega)
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hbl : bl1 = bl2 := by omega
  have hox : s1.inOneX = s2.inOneX := Fin.ext (by omega)
  have hi' : i1 = i2 := by cases i1 <;> cases i2 <;> simp_all [bi1, bi2]
  have hf' : f1 = f2 := by cases f1 <;> cases f2 <;> simp_all [bf1, bf2]
  have hm : s1.merged = s2.merged := by cases hm1 : s1.merged <;> cases hm2 : s2.merged <;> simp_all [bm1, bm2]
  have hrn : s1.reqNext = s2.reqNext := by cases hr1' : s1.reqNext <;> cases hr2' : s2.reqNext <;> simp_all [br1, br2]
  have hlb : s1.leftBusy = s2.leftBusy := by cases hl1' : s1.leftBusy <;> cases hl2' : s2.leftBusy <;> simp_all [bl1, bl2]
  have hrc : s1.rClosed = s2.rClosed := by omega
  have hrt : s1.rTele = s2.rTele := by omega
  have hh6 : s1.has60 = s2.has60 := by rw [hz1.2.2.1, hz2.2.2.1]
  have hag : s1.age = s2.age := by omega
  have har : s1.atR = s2.atR := Fin.ext (by omega)
  rcases s1 with ⟨a1,b1,c1,d1,e1,f1',g1,h1',i1',j1,k1⟩
  rcases s2 with ⟨a2,b2,c2,d2,e2,f2',g2,h2',i2',j2,k2⟩
  dsimp only at hpp hpv hm hrn hrc hrt hh6 hlb hox hag har
  subst hp hi' hf' hl hr hpp hpv hm hrn hrc hrt hh6 hlb hox hag har
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma mntiL_decode {l4 : Nat} {s : FrozenState}
    (hlt : mntiL_gidOf l4 s < mntiL_NG) (hl4 : l4 ≤ 22)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) :
    let g := mntiL_gidOf l4 s
    mnti_gPh.get g = 0 ∧ mnti_gL4.get g = l4 ∧ mnti_gFS.get g = s := by
  unfold mntiL_gidOf at hlt
  by_cases h3 : (s.prevPrev == .st3 || s.prev == .st3) = true
  · simp [h3] at hlt; exact absurd hlt (by decide)
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hlt
    have h3s : s.prevPrev ≠ .st3 ∧ s.prev ≠ .st3 := ⟨fun h => h3 (by simp [h]), fun h => h3 (by simp [h])⟩
    set g := bsearchT16_24 mnti_gCode mnti_NG (mnti_rawCode 0 false false l4 0 s)
    have hg_eq : mntiL_gidOf l4 s = g := by unfold mntiL_gidOf; simp [h3, g]
    have hglt : g < mnti_NG := lt_trans hlt (by decide : mntiL_NG < mnti_NG)
    dsimp only; rw [hg_eq]
    have hinv := bsearchT16_24_sound hglt
    have hm := mnti_meta_all g hglt; unfold mnti_checkMetaOne at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hm
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hl4'⟩, hr4'⟩, hpp'⟩, hp'⟩, hrc'⟩, hrt'⟩, hh6'⟩, hag'⟩, har'⟩, _⟩, hceq'⟩ := hm.1
    have hcd := hceq'.trans hinv
    obtain ⟨hp, _, _, hl, _, hs⟩ := mnti_rawCode_inj hl4' hl4 hr4' (by omega) ⟨hpp', hp'⟩ h3s ⟨hrc', hrt', hh6', hag', har'⟩ hz hcd
    exact ⟨hp, hl, hs⟩

private lemma mntiR_decode {is33 lf : Bool} {l4 r4 : Nat} {s : FrozenState}
    (hlt : mntiR_gidOf is33 lf l4 r4 s < mnti_NG) (hl4 : l4 ≤ 22) (hr4 : r4 ≤ 22)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) :
    let g := mntiR_gidOf is33 lf l4 r4 s
    mnti_gPh.get g = 1 ∧ mnti_gIs33.get g = is33 ∧ mnti_gLf.get g = lf ∧
    mnti_gL4.get g = l4 ∧ mnti_gR4.get g = r4 ∧ mnti_gFS.get g = stripLB s := by
  unfold mntiR_gidOf at hlt
  by_cases h3 : (s.prevPrev == .st3 || s.prev == .st3) = true
  · simp [h3] at hlt
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hlt
    have h3s : (stripLB s).prevPrev ≠ .st3 ∧ (stripLB s).prev ≠ .st3 := ⟨fun h => h3 (by simp [stripLB] at h; simp [h]), fun h => h3 (by simp [stripLB] at h; simp [h])⟩
    set g := bsearchT16_24 mnti_gCode mnti_NG (mnti_rawCode 1 is33 lf l4 r4 (stripLB s))
    have hg_eq : mntiR_gidOf is33 lf l4 r4 s = g := by unfold mntiR_gidOf; simp [h3, g]
    dsimp only; rw [hg_eq]
    have hinv := bsearchT16_24_sound hlt
    have hm := mnti_meta_all g hlt; unfold mnti_checkMetaOne at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hm
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hl4'⟩, hr4'⟩, hpp'⟩, hp'⟩, hrc'⟩, hrt'⟩, hh6'⟩, hag'⟩, har'⟩, _⟩, hceq'⟩ := hm.1
    have hcd := hceq'.trans hinv
    have hzs : (stripLB s).rClosed = 0 ∧ (stripLB s).rTele = 0 ∧ (stripLB s).has60 = false ∧ (stripLB s).age = 0 ∧ (stripLB s).atR.val = 0 := by
      simp [stripLB, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
    exact mnti_rawCode_inj hl4' hl4 hr4' hr4 ⟨hpp', hp'⟩ h3s ⟨hrc', hrt', hh6', hag', har'⟩ hzs hcd

theorem mntiL_step_mem {iid l4 : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hlt : mntiL_gidOf l4 s < mntiL_NG) (hl4 : l4 < 22) (hc : c ≠ .st3)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0)
    (htr : (b, s') ∈ frozenTransitions 0 s (l4 + 1) c) :
    mntiL_gidOf (l4 + 1) s' < mntiL_NG ∧
    (s'.rClosed = 0 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ s'.age = 0 ∧ s'.atR.val = 0) ∧
    (mntiL_gidOf l4 s, mntiL_gidOf (l4 + 1) s', b.params s c) ∈ (mnti_table iid).edges := by
  obtain ⟨hph, hl_eq, hs_eq⟩ := mntiL_decode hlt (by omega) hz
  set g := mntiL_gidOf l4 s
  have hglt : g < mnti_NG := lt_trans hlt (by decide : mntiL_NG < mnti_NG)
  have hm := mnti_meta_all g hglt; unfold mnti_checkMetaOne at hm
  simp only [Bool.and_eq_true] at hm
  have hsteps := hm.2; rw [hph, hl_eq, hs_eq] at hsteps
  simp only [beq_self_eq_true, ↓reduceIte, hl4] at hsteps
  have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
  have h2 := List.all_eq_true.mp h1 (b, s') htr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨h2.1, frozenTransitions0_inv hz htr, ?_⟩
  obtain ⟨⟨g2', rid'⟩, her_mem, her_ok⟩ := List.any_eq_true.mp h2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at her_ok
  rw [← her_ok.1, ← her_ok.2]; exact mkFixTableV2_mem_edges hglt her_mem

theorem mntiR_step_mem {iid : Nat} {is33 lf : Bool} {l4 r4 : Nat} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch}
    (hlt : mntiR_gidOf is33 lf l4 r4 s < mnti_NG) (hl4 : l4 ≤ 22) (hr4 : r4 < mnti_maxR is33 l4 lf)
    (hc : c ≠ .st3)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0)
    (htr : (b, s') ∈ frozenTransitions 0 s (r4 + 1) c) :
    mntiR_gidOf is33 lf l4 (r4 + 1) s' < mnti_NG ∧
    (s'.rClosed = 0 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ s'.age = 0 ∧ s'.atR.val = 0) ∧
    (mntiR_gidOf is33 lf l4 r4 s, mntiR_gidOf is33 lf l4 (r4 + 1) s', b.params s c) ∈ (mnti_table iid).edges := by
  have hr22 : r4 ≤ 22 := by
    have hmr : mnti_maxR is33 l4 lf ≤ 22 := by
      unfold mnti_maxR mnti_maxRList; clear hlt hr4
      cases is33 <;> cases lf <;> match l4 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 => decide | _ + 23 => omega
    omega
  obtain ⟨hph, hi_eq, hlf_eq, hl_eq, hr_eq, hs_eq⟩ := mntiR_decode hlt hl4 hr22 hz
  set g := mntiR_gidOf is33 lf l4 r4 s
  have hm := mnti_meta_all g hlt; unfold mnti_checkMetaOne at hm
  simp only [Bool.and_eq_true] at hm
  have hsteps := hm.2; rw [hph, hi_eq, hlf_eq, hl_eq, hr_eq, hs_eq] at hsteps
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hr4] at hsteps
  obtain ⟨b', s'', htr_sl, hpar_eq, _, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
  have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
  have h2 := List.all_eq_true.mp h1 (b', s'') htr_sl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have hgid_eq : mntiR_gidOf is33 lf l4 (r4 + 1) s' = mntiR_gidOf is33 lf l4 (r4 + 1) s'' := by
    unfold mntiR_gidOf
    have hpp_e : s''.prevPrev = s'.prevPrev := by simpa [stripLB] using congrArg FrozenState.prevPrev hsl_eq
    have hp_e : s''.prev = s'.prev := by simpa [stripLB] using congrArg FrozenState.prev hsl_eq
    rw [hpp_e, hp_e, hsl_eq]
  refine ⟨hgid_eq ▸ h2.1, frozenTransitions0_inv hz htr, ?_⟩
  obtain ⟨⟨g2', rid'⟩, her_mem, her_ok⟩ := List.any_eq_true.mp h2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at her_ok
  have hg2_eq : g2' = mntiR_gidOf is33 lf l4 (r4 + 1) s' := her_ok.1.trans hgid_eq.symm
  have hp_eq : mnti_rcps.get rid' = b.params s c := her_ok.2.trans hpar_eq
  rw [← hg2_eq, ← hp_eq]; exact mkFixTableV2_mem_edges hlt her_mem

theorem mntiL_init_std {iid : Nat} (hi : iid < mnti_Ninp)
    {P13 : List DP13} {tL_in : Bool} (hpin : poolGet (mnti_inpPin.get iid) = (.std P13, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let g0 := mntiL_gidOf 1 (frozenInit c1)
    g0 < mntiL_NG ∧
    poolLeBool DP10.leBool ((mnti_table iid).poolAt g0)
      (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt
        (poolPrepNonM1 tL_in true (mnti_inpFirst.get iid) (mnti_inpEm.get iid) P13)) = true := by
  have hc := checkRangeFast_sound mnti_init_ok (Nat.zero_le iid) hi
  unfold mnti_checkInitOne at hc; simp only [Bool.and_eq_true] at hc
  have hmem : c1 ∈ ([V10ColState.st2, .st1R, .st1X, .st0] : List V10ColState) := by cases c1 <;> simp_all
  have h1' := List.all_eq_true.mp hc.1 c1 hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
  refine ⟨h1'.1, ?_⟩; rw [mnti_table, mkFixTableV2_poolAt (lt_trans h1'.1 (by decide : mntiL_NG < mnti_NG))]
  by_cases h0 : mnti_nodePool iid (mntiL_gidOf 1 (frozenInit c1)) = 0
  · rw [h0, mnti_pools0]; exact poolLeBool_sink_poolI mnti_vecs0 _
  · have h2 := h1'.2; simp only [beq_iff_eq, h0, ↓reduceIte, hpin] at h2
    have hch0 : ∀ d : DP13, (if tL_in = true then d.chargeXp 0 else d) = d := fun d => by cases tL_in <;> rfl
    have h2' : P13.all (fun d => (decodePoolI mnti_stMap mnti_vecs (mnti_pools.get (mnti_nodePool iid (mntiL_gidOf 1 (frozenInit c1))))).any
        (fun w => DP10.leBool w (initRunFromFrontier tL_in tL_in c1.hasL c1.qExt (if !mnti_inpFirst.get iid && mnti_inpEm.get iid != 1 then d.closeS else d)))) = true := by
      rw [List.all_eq_true]; intro d hd; have := List.all_eq_true.mp h2 d hd
      rw [hch0] at this
      obtain ⟨vid, hvm, hle⟩ := List.any_eq_true.mp this
      rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI mnti_stMap (mnti_vecs.get vid), List.mem_map.mpr ⟨vid, hvm, rfl⟩, by simpa only [Bool.and_eq_true] using hle⟩
    unfold poolPrepNonM1
    simp only [Bool.not_true, Bool.and_false]
    by_cases hcl : (!mnti_inpFirst.get iid && mnti_inpEm.get iid != 1) = true
    · simp only [hcl, ↓reduceIte] at h2' ⊢; unfold poolInitRunFromFrontier poolCloseS13; exact poolLeBool_paretoMap2_fast h2'
    · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h2' ⊢; unfold poolInitRunFromFrontier; exact poolLeBool_paretoMap_fast_dp10 h2'

theorem mntiL_init_m1 {iid : Nat} (hi : iid < mnti_Ninp)
    {P14 : List DP14} {tL_in : Bool} (hpin : poolGet (mnti_inpPin.get iid) = (.m1 P14, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let g0 := mntiL_gidOf 1 (frozenInit c1)
    g0 < mntiL_NG ∧
    poolLeBool DP10.leBool ((mnti_table iid).poolAt g0)
      (poolInitRunFromM1 (mnti_inpEm.get iid == 2) c1.hasL (decide (c1 = .st2)) c1.qExt
        (if c1 = .st2 then 1 else 2) P14) = true := by
  have hc := checkRangeFast_sound mnti_init_ok (Nat.zero_le iid) hi
  unfold mnti_checkInitOne at hc; simp only [Bool.and_eq_true] at hc
  have hmem : c1 ∈ ([V10ColState.st2, .st1R, .st1X, .st0] : List V10ColState) := by cases c1 <;> simp_all
  have h1' := List.all_eq_true.mp hc.1 c1 hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
  refine ⟨h1'.1, ?_⟩; rw [mnti_table, mkFixTableV2_poolAt (lt_trans h1'.1 (by decide : mntiL_NG < mnti_NG))]
  by_cases h0 : mnti_nodePool iid (mntiL_gidOf 1 (frozenInit c1)) = 0
  · rw [h0, mnti_pools0]; exact poolLeBool_sink_poolI mnti_vecs0 _
  · have h2 := h1'.2; simp only [beq_iff_eq, h0, ↓reduceIte, hpin] at h2
    have his2 : (c1 == V10ColState.st2) = decide (c1 = .st2) := by cases c1 <;> rfl
    have hqb : (if (c1 == V10ColState.st2) = true then 1 else 2) = (if c1 = .st2 then 1 else 2) := by cases c1 <;> rfl
    have h2' : P14.all (fun d => (decodePoolI mnti_stMap mnti_vecs (mnti_pools.get (mnti_nodePool iid (mntiL_gidOf 1 (frozenInit c1))))).any
        (fun w => DP10.leBool w (initRunFromM1 (mnti_inpEm.get iid == 2) c1.hasL (decide (c1 = .st2)) c1.qExt (if c1 = .st2 then 1 else 2) d))) = true := by
      rw [List.all_eq_true]; intro d hd; have := List.all_eq_true.mp h2 d hd
      obtain ⟨vid, hvm, hle⟩ := List.any_eq_true.mp this
      rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI mnti_stMap (mnti_vecs.get vid), List.mem_map.mpr ⟨vid, hvm, rfl⟩, by simpa only [his2, hqb] using hle⟩
    unfold poolInitRunFromM1; exact poolLeBool_paretoMap_fast_dp10 h2'

private lemma poolLeBool_dp6_paretoMap_fast {α : Type} {f : α → DP6} {A : List DP6} {P : List α}
    (h : P.all (fun x => A.any fun w => DP6.leBool w (f x)) = true) :
    poolLeBool DP6.leBool A (paretoMap DP6.leBool f P) = true :=
  poolLeBool_paretoMap_of_forall h

private lemma mnti_init_L0_std {iid : Nat} (hi : iid < mnti_Ninp)
    (hne : mnti_o6PidOf iid 0 false false ≠ 0)
    {P13 : List DP13} {tL_in : Bool} (hpin : poolGet (mnti_inpPin.get iid) = (.std P13, tL_in)) :
    poolLeBool DP6.leBool (mnti_open6 iid 0 false false)
      (poolFrontierToOpen6L0 tL_in (poolPrepNonM1 tL_in true (mnti_inpFirst.get iid) (mnti_inpEm.get iid) P13)) = true := by
  have hc := checkRangeFast_sound mnti_init_ok (Nat.zero_le iid) hi
  unfold mnti_checkInitOne at hc; simp only [Bool.and_eq_true] at hc
  have h2 := hc.2; simp only [beq_iff_eq, hne, ↓reduceIte, hpin] at h2
  have hch0 : ∀ d : DP13, (if tL_in = true then d.chargeXp 0 else d) = d := fun d => by cases tL_in <;> rfl
  have h2' : P13.all (fun d => (mnti_open6 iid 0 false false).any
      (fun w => DP6.leBool w (frontierToOpen6L0 tL_in (if !mnti_inpFirst.get iid && mnti_inpEm.get iid != 1 then d.closeS else d)))) = true := by
    rw [List.all_eq_true]; intro d hd; have := List.all_eq_true.mp h2 d hd
    rw [hch0] at this
    obtain ⟨wi, hwm, hle⟩ := List.any_eq_true.mp this
    rw [List.any_eq_true]; unfold mnti_open6 decodePoolI6; exact ⟨decodeVecI6 wi, List.mem_map.mpr ⟨wi, hwm, rfl⟩, by simpa only [Bool.and_eq_true] using hle⟩
  unfold poolPrepNonM1 poolFrontierToOpen6L0
  simp only [Bool.not_true, Bool.and_false]
  by_cases hcl : (!mnti_inpFirst.get iid && mnti_inpEm.get iid != 1) = true
  · simp only [hcl, ↓reduceIte] at h2' ⊢; unfold poolCloseS13; exact poolLeBool_paretoMap2_fast h2'
  · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h2' ⊢; exact poolLeBool_dp6_paretoMap_fast h2'

private lemma mnti_init_L0_m1 {iid : Nat} (hi : iid < mnti_Ninp)
    (hne : mnti_o6PidOf iid 0 false false ≠ 0)
    {P14 : List DP14} {tL_in : Bool} (hpin : poolGet (mnti_inpPin.get iid) = (.m1 P14, tL_in)) :
    poolLeBool DP6.leBool (mnti_open6 iid 0 false false) (poolM1OutToOpen6L0 P14) = true := by
  have hc := checkRangeFast_sound mnti_init_ok (Nat.zero_le iid) hi
  unfold mnti_checkInitOne at hc; simp only [Bool.and_eq_true] at hc
  have h2 := hc.2; simp only [beq_iff_eq, hne, ↓reduceIte, hpin] at h2
  have h2' : P14.all (fun d => (mnti_open6 iid 0 false false).any (fun w => DP6.leBool w (m1OutToOpen6L0 d))) = true := by
    rw [List.all_eq_true]; intro d hd; have := List.all_eq_true.mp h2 d hd
    obtain ⟨wi, hwm, hle⟩ := List.any_eq_true.mp this
    rw [List.any_eq_true]; unfold mnti_open6 decodePoolI6; exact ⟨decodeVecI6 wi, List.mem_map.mpr ⟨wi, hwm, rfl⟩, hle⟩
  unfold poolM1OutToOpen6L0; exact poolLeBool_dp6_paretoMap_fast h2'

private lemma mnti_checkExtO6At_sound {j p1 oid : Nat} {l4g2 : Bool} {s : FrozenState}
    (hj : j < mnti_Neo6) (hp1 : p1 < mnti_Mp) (hoid : oid < mnti_Mo6)
    (hkey : mnti_extO6Key.get j = mnti_packExtO6 (mnti_specO6Id l4g2 s) p1 oid) :
    poolLeBool DP6.leBool (decodePoolI6 (mnti_o6PoolsI.get oid))
      (poolExtractRunToOpen6 l4g2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
        (decodePoolI mnti_stMap mnti_vecs (mnti_pools.get p1))) = true := by
  have h := mnti_eo6_all j hj; unfold mnti_checkExtO6At at h; rw [hkey] at h
  unfold mnti_packExtO6 at h
  have hm1 : ((mnti_specO6Id l4g2 s * mnti_Mp + p1) * mnti_Mo6 + oid) % mnti_Mo6 = oid := by rw [Nat.mul_comm _ mnti_Mo6, Nat.mul_add_mod, Nat.mod_eq_of_lt hoid]
  have hd1 : ((mnti_specO6Id l4g2 s * mnti_Mp + p1) * mnti_Mo6 + oid) / mnti_Mo6 = mnti_specO6Id l4g2 s * mnti_Mp + p1 := by rw [Nat.mul_comm _ mnti_Mo6, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoid, add_zero]
  have hm2 : (mnti_specO6Id l4g2 s * mnti_Mp + p1) % mnti_Mp = p1 := by rw [Nat.mul_comm _ mnti_Mp, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1]
  have hd2 : (mnti_specO6Id l4g2 s * mnti_Mp + p1) / mnti_Mp = mnti_specO6Id l4g2 s := by rw [Nat.mul_comm _ mnti_Mp, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hp1, add_zero]
  simp only [hm1, hd1, hm2, hd2, Bool.and_eq_true, decide_eq_true_eq] at h
  have hrow := checkRangeFast_sound mnti_extO6Tbl_ok (Nat.zero_le _) h.1
  unfold mnti_checkExtO6TblRow at hrow; dsimp only at hrow
  have hsp : ∀ b0 b1 b2 b3 b4 : Bool,
      let sp := ((((if b0 then 1 else 0) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)) * 2 + (if b4 then 1 else 0)
      ((sp % 2) == 1) = b4 ∧ (((sp / 2) % 2) == 1) = b3 ∧ ((((sp / 2) / 2) % 2) == 1) = b2 ∧
      (((((sp / 2) / 2) / 2) % 2) == 1) = b1 ∧ ((((sp / 2) / 2) / 2) / 2 == 1) = b0 := by
    intro b0 b1 b2 b3 b4; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  obtain ⟨h4, h3, h2, h1, h0⟩ := hsp l4g2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
  unfold mnti_specO6Id at hrow; rw [h4, h3, h2, h1, h0] at hrow
  exact checkPoolExtO6V2_sound hrow h.2

private lemma mnti_checkPhAAt_sound {j extWa oid midId : Nat} {l4z has_sL aqL sa : Bool}
    (hj : j < mnti_NphA) (hext : extWa < 5) (hoid : oid < mnti_Mo6) (hmid : midId < mnti_Mmid)
    (hkey : mnti_phAKey.get j = mnti_packPhA l4z has_sL aqL sa extWa oid midId) :
    poolLeBool DPMidNt.leBool (decodePoolIMid (mnti_midPoolsI.get midId))
      (poolBridgeMidNtStepA l4z has_sL aqL sa extWa (decodePoolI6 (mnti_o6PoolsI.get oid))) = true := by
  have h := mnti_phA_all j hj; unfold mnti_checkPhAAt at h; rw [hkey] at h; unfold mnti_packPhA at h
  set sp := mnti_packPhASp l4z has_sL aqL sa extWa
  have hm1 : ((sp * mnti_Mo6 + oid) * mnti_Mmid + midId) % mnti_Mmid = midId := by rw [Nat.mul_comm _ mnti_Mmid, Nat.mul_add_mod, Nat.mod_eq_of_lt hmid]
  have hd1 : ((sp * mnti_Mo6 + oid) * mnti_Mmid + midId) / mnti_Mmid = sp * mnti_Mo6 + oid := by rw [Nat.mul_comm _ mnti_Mmid, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hmid, add_zero]
  have hm2 : (sp * mnti_Mo6 + oid) % mnti_Mo6 = oid := by rw [Nat.mul_comm _ mnti_Mo6, Nat.mul_add_mod, Nat.mod_eq_of_lt hoid]
  have hd2 : (sp * mnti_Mo6 + oid) / mnti_Mo6 = sp := by rw [Nat.mul_comm _ mnti_Mo6, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoid, add_zero]
  simp only [hm1, hd1, hm2, hd2, Bool.and_eq_true, decide_eq_true_eq] at h
  have hrow := mnti_phATbl_all sp h.1
  unfold mnti_checkPhATblRow at hrow; dsimp only at hrow
  have hh : sp % 5 = extWa ∧ ((sp / 5) % 2 == 1) = sa ∧ (((sp / 5) / 2) % 2 == 1) = aqL ∧
      ((((sp / 5) / 2) / 2) % 2 == 1) = has_sL ∧ ((((sp / 5) / 2) / 2) / 2 == 1) = l4z := by
    have hsp : sp = ((((if l4z then 1 else 0) * 2 + (if has_sL then 1 else 0)) * 2 + (if aqL then 1 else 0)) * 2 + (if sa then 1 else 0)) * 5 + extWa := rfl
    rw [hsp]; cases l4z <;> cases has_sL <;> cases aqL <;> cases sa <;> refine ⟨by omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := hh; rw [h0, h1, h2, h3, h4] at hrow
  exact checkPoolBrPhAV2_sound hrow h.2

private lemma mnti_checkPhBR0At_sound {j extWb midId pout : Nat} {aw aqR : Bool}
    (hj : j < mnti_NphBR0) (hext : extWb < 5) (hmid : midId < mnti_Mmid) (hpout : pout < 4096)
    (hkey : mnti_phBR0Key.get j = mnti_packPhBR0 aw aqR extWb midId pout) :
    poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolBridgeMidNtToR0 aw aqR extWb (decodePoolIMid (mnti_midPoolsI.get midId))) = true := by
  have h := mnti_phBR0_all j hj; unfold mnti_checkPhBR0At at h; rw [hkey] at h; unfold mnti_packPhBR0 at h
  set sp := mnti_packPhBR0Sp aw aqR extWb
  have hm1 : ((sp * mnti_Mmid + midId) * 4096 + pout) % 4096 = pout := by rw [Nat.mul_comm _ 4096, Nat.mul_add_mod, Nat.mod_eq_of_lt hpout]
  have hd1 : ((sp * mnti_Mmid + midId) * 4096 + pout) / 4096 = sp * mnti_Mmid + midId := by rw [Nat.mul_comm _ 4096, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hpout, add_zero]
  have hm2 : (sp * mnti_Mmid + midId) % mnti_Mmid = midId := by rw [Nat.mul_comm _ mnti_Mmid, Nat.mul_add_mod, Nat.mod_eq_of_lt hmid]
  have hd2 : (sp * mnti_Mmid + midId) / mnti_Mmid = sp := by rw [Nat.mul_comm _ mnti_Mmid, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hmid, add_zero]
  simp only [hm1, hd1, hm2, hd2, Bool.and_eq_true, decide_eq_true_eq] at h
  have hrow := checkRangeFast_sound mnti_phBR0Tbl_ok (Nat.zero_le sp) h.1.1
  have hpout_ok := mnti_outPool_all pout h.1.2
  unfold mnti_checkPhBR0TblRow at hrow; dsimp only at hrow; unfold mnti_checkOutPoolOne at hpout_ok
  have hh : sp % 5 = extWb ∧ ((sp / 5) % 2 == 1) = aqR ∧ ((sp / 5) / 2 == 1) = aw := by
    have hsp : sp = ((if aw then 1 else 0) * 2 + (if aqR then 1 else 0)) * 5 + extWb := rfl
    rw [hsp]; cases aw <;> cases aqR <;> refine ⟨by omega, by simp; omega, by simp; omega⟩
  obtain ⟨h0, h1, h2⟩ := hh; rw [h0, h1, h2] at hrow
  exact checkPoolBrPhBR0V2_sound hpout_ok hrow h.2

private lemma mnti_checkPhBRunAt_sound {j extWb qR1 midId pdst : Nat} {has_rR aw aqR ra : Bool}
    (hj : j < mnti_NphBRun) (hext : extWb < 5) (hq : qR1 < 2) (hmid : midId < mnti_Mmid) (hpdst : pdst < mnti_Mp)
    (hkey : mnti_phBRunKey.get j = mnti_packPhBRun has_rR aw aqR ra extWb qR1 midId pdst) :
    poolLeBool DP10.leBool (decodePoolI mnti_stMap mnti_vecs (mnti_pools.get pdst))
      (poolBridgeMidNtToRun has_rR aw aqR ra extWb qR1 (decodePoolIMid (mnti_midPoolsI.get midId))) = true := by
  have h := mnti_phBRun_all j hj; unfold mnti_checkPhBRunAt at h; rw [hkey] at h; unfold mnti_packPhBRun at h
  set sp := mnti_packPhBRunSp has_rR aw aqR ra extWb qR1
  have hm1 : ((sp * mnti_Mmid + midId) * mnti_Mp + pdst) % mnti_Mp = pdst := by rw [Nat.mul_comm _ mnti_Mp, Nat.mul_add_mod, Nat.mod_eq_of_lt hpdst]
  have hd1 : ((sp * mnti_Mmid + midId) * mnti_Mp + pdst) / mnti_Mp = sp * mnti_Mmid + midId := by rw [Nat.mul_comm _ mnti_Mp, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hpdst, add_zero]
  have hm2 : (sp * mnti_Mmid + midId) % mnti_Mmid = midId := by rw [Nat.mul_comm _ mnti_Mmid, Nat.mul_add_mod, Nat.mod_eq_of_lt hmid]
  have hd2 : (sp * mnti_Mmid + midId) / mnti_Mmid = sp := by rw [Nat.mul_comm _ mnti_Mmid, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hmid, add_zero]
  simp only [hm1, hd1, hm2, hd2, Bool.and_eq_true, decide_eq_true_eq] at h
  have hrow := mnti_phBRunTbl_all sp h.1
  unfold mnti_checkPhBRunTblRow at hrow; dsimp only at hrow
  have hh : sp % 2 = qR1 ∧ (sp / 2) % 5 = extWb ∧ (((sp / 2) / 5) % 2 == 1) = ra ∧
      ((((sp / 2) / 5) / 2) % 2 == 1) = aqR ∧ (((((sp / 2) / 5) / 2) / 2) % 2 == 1) = aw ∧
      (((((sp / 2) / 5) / 2) / 2) / 2 == 1) = has_rR := by
    have hsp : sp = (((((if has_rR then 1 else 0) * 2 + (if aw then 1 else 0)) * 2 + (if aqR then 1 else 0)) * 2 + (if ra then 1 else 0)) * 5 + extWb) * 2 + qR1 := rfl
    rw [hsp]; cases has_rR <;> cases aw <;> cases aqR <;> cases ra <;> refine ⟨by omega, by omega, by simp; omega, by simp; omega, by simp; omega, by simp; omega⟩
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hh; rw [h0, h1, h2, h3, h4, h5] at hrow
  exact checkPoolBrPhBRunV2_sound hrow h.2

private lemma mnti_extByVExt_sound {kind p1 pid_out : Nat} {m2 : Bool} {s : FrozenState}
    (hk : kind ≤ 2) (hpout : pid_out < mnti_NoutMax)
    (hcov : checkPoolExtByVExt mnti_Mv mnti_pools mnti_vExt (mnti_specExtId kind m2 s) p1 pid_out = true) :
    (kind = 0 → poolLeBool DP13.leBool (poolGetStd13 pid_out)
      (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0
        (decodePoolI mnti_stMap mnti_vecs (mnti_pools.get p1))) = true) ∧
    (kind = 1 → poolLeBool DP13.leBool (poolGetStd13 pid_out)
      (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false true 0
        (decodePoolI mnti_stMap mnti_vecs (mnti_pools.get p1))) = true) ∧
    (kind = 2 → poolLeBool DP13.leBool (poolGetStd13 pid_out)
      (poolExtractRunToM1In m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false
        (decodePoolI mnti_stMap mnti_vecs (mnti_pools.get p1))) = true) := by
  have hpout_ok := mnti_outPool_all pid_out hpout
  unfold mnti_checkOutPoolOne at hpout_ok
  set sp := mnti_specExtId kind m2 s
  have hsp_all : ∀ k ≤ 2, ∀ b0 b1 b2 b3 b4 : Bool,
      let sp' := ((((k * 2 + (if b0 then 1 else 0)) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)) * 2 + (if b4 then 1 else 0)
      sp' < 96 ∧ ((sp' % 2) == 1) = b4 ∧ (((sp' / 2) % 2) == 1) = b3 ∧ ((((sp' / 2) / 2) % 2) == 1) = b2 ∧
      (((((sp' / 2) / 2) / 2) % 2) == 1) = b1 ∧ ((((((sp' / 2) / 2) / 2) / 2) % 2) == 1) = b0 ∧
      ((((((sp' / 2) / 2) / 2) / 2) / 2)) = k := by
    intro k hk' b0 b1 b2 b3 b4
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  obtain ⟨hsp_lt, h4, h3, h2, h1, h0, hkd⟩ := hsp_all kind hk m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
  have hrow := mnti_extTbl_all sp hsp_lt
  unfold mnti_checkExtTblRow at hrow; dsimp only at hrow
  have h4' : (sp % 2 == 1) = s.merged := h4
  have h3' : ((sp / 2) % 2 == 1) = s.prev.hasL := h3
  have h2' : (((sp / 2) / 2) % 2 == 1) = s.prev.hasR := h2
  have h1' : ((((sp / 2) / 2) / 2) % 2 == 1) = s.prevPrev.hasR := h1
  have h0' : (((((sp / 2) / 2) / 2) / 2) % 2 == 1) = m2 := h0
  have hkd' : (((((sp / 2) / 2) / 2) / 2) / 2) = kind := hkd
  rw [h4', h3', h2', h1', h0', hkd'] at hrow
  refine ⟨fun he0 => ?_, fun he1 => ?_, fun he2 => ?_⟩
  · subst he0; simp only [beq_self_eq_true, ↓reduceIte] at hrow; exact poolExtFrontierByVExt_sound hpout_ok mnti_vext_all hcov hrow
  · subst he1; simp only [Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrow; exact poolExtFrontierByVExt_sound hpout_ok mnti_vext_all hcov hrow
  · subst he2; simp only [Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrow; exact poolExtM1InByVExt_sound hpout_ok mnti_vext_all hcov hrow

private lemma v10Lookup_pair_le {tbl : List (Nat × List (Nat × Nat))} {a b cid hi : Nat}
    (hall : tbl.all (fun e => e.2.all fun p => decide (p.1 ≤ hi) && decide (p.2 ≤ hi)) = true)
    (h : v10Lookup tbl (a, b) = some cid) : a ≤ hi ∧ b ≤ hi :=
  (v10Lookup_spec h (P := fun _ => True) (Q := fun _ p => p.1 ≤ hi ∧ p.2 ≤ hi) (fun e he =>
    ⟨trivial, fun y hy => by
      have := List.all_eq_true.mp (List.all_eq_true.mp hall e he) y hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this⟩)).2

private lemma mntiCanon_bounds {is33 lf rf : Bool} {l4 r4 cid : Nat}
    (h : mntiCanon is33 lf rf l4 r4 = some cid) : l4 ≤ 22 ∧ r4 ≤ 22 := by
  unfold mntiCanon at h
  cases is33 <;> cases lf <;> cases rf <;> exact v10Lookup_pair_le (by decide) h

theorem mnti_edge_sound {eid : Nat} (heid : eid < 4534)
    {pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hcid : mnti_isCid cid = true) :
    let iid := mnti_edgeIid.get eid
    iid < mnti_Ninp ∧ mnti_inpPin.get iid = pid_in ∧ mnti_inpEm.get iid = em_in ∧
    mnti_inpFirst.get iid = is_first ∧
    ∃ A : List DP13, poolGet pid_out = (.std A, true) ∧
      ∀ is33 lf rf l4 r4, mntiCanon is33 lf rf l4 r4 = some cid →
        l4 ≤ 22 ∧ r4 ≤ 22 ∧
        (l4 = 0 → lf = false ∧
          (∀ P13 tL, poolGet pid_in = (.std P13, tL) →
            poolLeBool DP6.leBool (mnti_open6 iid 0 false false)
              (poolFrontierToOpen6L0 tL (poolPrepNonM1 tL true is_first em_in P13)) = true) ∧
          (∀ P14 tL, poolGet pid_in = (.m1 P14, tL) →
            poolLeBool DP6.leBool (mnti_open6 iid 0 false false) (poolM1OutToOpen6L0 P14) = true)) ∧
        (1 ≤ l4 → ∀ s : FrozenState,
          (s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) →
          mntiL_gidOf l4 s < mntiL_NG → lf = (decide (2 ≤ l4) && !s.leftBusy) →
          poolLeBool DP6.leBool (mnti_open6 iid l4 lf s.prev.hasR)
            (poolExtractRunToOpen6 (decide (2 ≤ l4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
              ((mnti_table iid).poolAt (mntiL_gidOf l4 s))) = true) ∧
        (∀ lowA lowB aw aqL has_sL sa : Bool,
          (is33 = true → lowA = false ∧ lowB = false ∧ ¬(aqL = true ∧ aw = true)) →
          (is33 = false → lowA ≠ lowB) →
          (l4 = 0 → has_sL = false) → (sa = true → has_sL = true) →
          mnti_open6 iid l4 lf has_sL ≠ [] →
          let eHi := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
          let extWa := if lowA then min (2 - (if sa then 1 else 0)) eHi else eHi
          poolLeBool DPMidNt.leBool (mnti_midNt iid is33 l4 lf lowA aw)
            (poolBridgeMidNtStepA (decide (l4 = 0)) has_sL aqL sa extWa (mnti_open6 iid l4 lf has_sL)) = true) ∧
        (r4 = 0 → em_out = 0 ∧ ∀ lowA lowB aw aqR : Bool,
          (is33 = true → lowA = false ∧ lowB = false ∧ ¬(aqR = true ∧ aw = true)) →
          (is33 = false → lowA ≠ lowB) →
          mnti_midNt iid is33 l4 lf lowA aw ≠ [] →
          let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
          let extWb := if lowB then min 2 eHi else eHi
          poolLeBool DP13.leBool A (poolBridgeMidNtToR0 aw aqR extWb (mnti_midNt iid is33 l4 lf lowA aw)) = true) ∧
        (1 ≤ r4 → r4 ≤ mnti_maxR is33 l4 lf ∧
          (∀ lowA lowB aw aqR ra : Bool, ∀ c1 : V10ColState, c1 ≠ .st3 → (ra = true → c1.hasL = true) →
            (is33 = true → lowA = false ∧ lowB = false ∧ ¬(aqR = true ∧ aw = true)) →
            (is33 = false → lowA ≠ lowB) →
            mnti_midNt iid is33 l4 lf lowA aw ≠ [] →
            let eHi := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
            let extWb := if lowB then min (2 - (if ra then 1 else 0)) eHi else eHi
            mntiR_gidOf is33 lf l4 1 (frozenInit c1) < mnti_NG ∧
            poolLeBool DP10.leBool ((mnti_table iid).poolAt (mntiR_gidOf is33 lf l4 1 (frozenInit c1)))
              (poolBridgeMidNtToRun c1.hasL aw aqR ra extWb c1.qExt (mnti_midNt iid is33 l4 lf lowA aw)) = true) ∧
          (∀ s : FrozenState,
            (s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) →
            mntiR_gidOf is33 lf l4 r4 s < mnti_NG → rf = (decide (2 ≤ r4) && decide (s.prev = .st2)) →
            (em_out = 0 → poolLeBool DP13.leBool A
              (poolExtractRunToFrontier (decide (2 ≤ r4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0
                ((mnti_table iid).poolAt (mntiR_gidOf is33 lf l4 r4 s))) = true) ∧
            (em_out = 1 → poolLeBool DP13.leBool A
              (poolExtractRunToFrontier (decide (2 ≤ r4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false true 0
                ((mnti_table iid).poolAt (mntiR_gidOf is33 lf l4 r4 s))) = true) ∧
            (em_out = 2 → poolLeBool DP13.leBool A
              (poolExtractRunToM1In (decide (2 ≤ r4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false
                ((mnti_table iid).poolAt (mntiR_gidOf is33 lf l4 r4 s))) = true))) := by
  have hc := mnti_edge_all eid heid
  unfold mnti_checkEdgeOne at hc; rw [he] at hc; dsimp only at hc
  simp only [hcid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hiid, hpin⟩, hem⟩, hisf⟩, ⟨hpout_lt, hokOut⟩⟩, hokItems⟩, hokRTgt⟩ := hc
  have hcid_b : 328 ≤ cid ∧ cid ≤ 351 := by unfold mnti_isCid at hcid; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcid; exact hcid
  cases hpo : poolGet pid_out with
  | mk jp tLo =>
    cases jp with
    | m1 _ => rw [hpo] at hokOut; cases hokOut
    | std A =>
      cases tLo with
      | false => rw [hpo] at hokOut; cases hokOut
      | true =>
        have hA : poolGetStd13 pid_out = A := by unfold poolGetStd13; rw [hpo]
        refine ⟨hiid, hpin, hem, hisf, A, rfl, fun is33 lf rf l4 r4 hcan => ?_⟩
        obtain ⟨hl4_le, hr4_le⟩ := mntiCanon_bounds hcan
        have hitem_mem : (is33, lf, rf, l4, r4) ∈ mnti_cidItems.get (cid - 328) := by
          have h1 := mnti_canon_all (cid - 328) (by omega); unfold mnti_checkCanonItemOne at h1
          have h2 := List.all_eq_true.mp h1 is33 (by cases is33 <;> simp)
          have h3 := List.all_eq_true.mp h2 lf (by cases lf <;> simp)
          have h4 := List.all_eq_true.mp h3 rf (by cases rf <;> simp)
          have h5 := List.all_eq_true.mp h4 l4 (List.mem_range.mpr (by omega))
          have h6 := List.all_eq_true.mp h5 r4 (List.mem_range.mpr (by omega))
          rw [show 328 + (cid - 328) = cid by omega, hcan] at h6
          simpa only [beq_self_eq_true, ↓reduceIte, List.elem_eq_mem, decide_eq_true_eq] using h6
        have hit := List.all_eq_true.mp hokItems (is33, lf, rf, l4, r4) hitem_mem
        dsimp only at hit; simp only [Bool.and_eq_true] at hit
        obtain ⟨⟨hokL, hokPhA⟩, hokPhB⟩ := hit
        refine ⟨hl4_le, hr4_le, ?_, ?_, ?_, ?_, ?_⟩
        · intro hl0; subst hl0
          simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hokL
          refine ⟨hokL.1, fun P13 tL hp13 => ?_, fun P14 tL hp14 => ?_⟩
          · rw [← hpin] at hp13; rw [← hisf, ← hem]; exact mnti_init_L0_std hiid hokL.2 hp13
          · rw [← hpin] at hp14; exact mnti_init_L0_m1 hiid hokL.2 hp14
        · intro hl1 s hz hlt hlf
          have hne0 : l4 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte] at hokL
          set g := mntiL_gidOf l4 s
          have hglt : g < mnti_NG := lt_trans hlt (by decide : mntiL_NG < mnti_NG)
          obtain ⟨hph, hl_e, hs_e⟩ := mntiL_decode hlt hl4_le hz
          have hg_mem : g ∈ mnti_lBucket.get (l4 * 2 + (if lf then 1 else 0)) := by
            have ht := mnti_tgt_all g hglt
            unfold mnti_checkTgtOne at ht; rw [hph, hl_e, hs_e] at ht
            simp only [beq_self_eq_true, ↓reduceIte, ← hlf, List.elem_eq_mem, decide_eq_true_eq] at ht; exact ht
          have hg_ok := List.all_eq_true.mp hokL g hg_mem; rw [hs_e] at hg_ok
          have hne_p : mnti_nodePool (mnti_edgeIid.get eid) g ≠ 0 := by
            intro h0; simp [h0] at hg_ok
          simp only [hne_p, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hg_ok
          have hj_eq := bsearchT16_24_sound hg_ok.2
          have hres := mnti_checkExtO6At_sound hg_ok.2 hg_ok.1.1 hg_ok.1.2 hj_eq
          rw [mnti_table, mkFixTableV2_poolAt hglt]; exact hres
        · intro lowA lowB aw aqL has_sL sa h33 hn33 hl0_s hsa_s hne_o6
          have h1 := List.all_eq_true.mp hokPhA lowA (by cases lowA <;> simp)
          have h2 := List.all_eq_true.mp h1 lowB (by cases lowB <;> simp)
          have h3 := List.all_eq_true.mp h2 aw (by cases aw <;> simp)
          have h4 := List.all_eq_true.mp h3 aqL (by cases aqL <;> simp)
          have hguard1 : ((is33 && (lowA || lowB || (aqL && aw))) || (!is33 && (lowA == lowB))) = false := by
            clear * - h33 hn33; cases is33 <;> cases lowA <;> cases lowB <;> cases aqL <;> cases aw <;> simp_all
          simp only [hguard1, Bool.false_eq_true, ↓reduceIte] at h4
          have h5 := List.all_eq_true.mp h4 has_sL (by cases has_sL <;> simp)
          have h6 := List.all_eq_true.mp h5 sa (by cases sa <;> simp)
          have hguard2 : ((l4 == 0 && has_sL) || (sa && !has_sL)) = false := by
            clear * - hl0_s hsa_s; cases l4 <;> cases has_sL <;> cases sa <;> simp_all
          have hne_b : (mnti_o6PoolsI.get (mnti_o6PidOf (mnti_edgeIid.get eid) l4 lf has_sL)).isEmpty = false := by
            cases heq : mnti_o6PoolsI.get (mnti_o6PidOf (mnti_edgeIid.get eid) l4 lf has_sL) with
            | nil => exact absurd (by simp [mnti_open6, decodePoolI6, heq]) hne_o6
            | cons _ _ => rfl
          simp only [hguard2, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h6
          have hj_eq := bsearchT16_24_sound h6.2
          have hbe : (l4 == 0) = decide (l4 = 0) := by cases l4 <;> rfl
          rw [hbe] at hj_eq
          have hext_lt : (if lowA = true then min (2 - if sa = true then 1 else 0) (4 - (if aqL = true then 1 else 0) - (if sa = true then 1 else 0) - if aw = true then 1 else 0) else 4 - (if aqL = true then 1 else 0) - (if sa = true then 1 else 0) - if aw = true then 1 else 0) < 5 := by
            cases lowA <;> cases aqL <;> cases sa <;> cases aw <;> decide
          exact mnti_checkPhAAt_sound h6.2 hext_lt h6.1.1 h6.1.2 hj_eq
        · intro hr0; subst hr0
          simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hokPhB
          refine ⟨hokPhB.1, fun lowA lowB aw aqR h33 hn33 hne_mid => ?_⟩
          have h1 := List.all_eq_true.mp hokPhB.2 lowA (by cases lowA <;> simp)
          have h2 := List.all_eq_true.mp h1 lowB (by cases lowB <;> simp)
          have h3 := List.all_eq_true.mp h2 aw (by cases aw <;> simp)
          have h4 := List.all_eq_true.mp h3 aqR (by cases aqR <;> simp)
          have hguard : ((is33 && (lowA || lowB || (aqR && aw))) || (!is33 && (lowA == lowB))) = false := by
            clear * - h33 hn33; cases is33 <;> cases lowA <;> cases lowB <;> cases aqR <;> cases aw <;> simp_all
          have hne_b : (mnti_midPoolsI.get (mnti_midPidOf (mnti_edgeIid.get eid) is33 l4 lf lowA aw)).isEmpty = false := by
            cases heq : mnti_midPoolsI.get (mnti_midPidOf (mnti_edgeIid.get eid) is33 l4 lf lowA aw) with
            | nil => exact absurd (by simp [mnti_midNt, decodePoolIMid, heq]) hne_mid
            | cons _ _ => rfl
          simp only [hguard, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h4
          have hj_eq := bsearchT16_24_sound h4.2
          have hext_lt : (if lowB = true then min 2 (4 - (if aw = true then 1 else 0) - if aqR = true then 1 else 0) else 4 - (if aw = true then 1 else 0) - if aqR = true then 1 else 0) < 5 := by
            cases lowB <;> cases aw <;> cases aqR <;> decide
          rw [← hA]; exact mnti_checkPhBR0At_sound h4.2 hext_lt h4.1.1 h4.1.2 hj_eq
        · intro hr1
          have hne0 : r4 ≠ 0 := by omega
          simp only [hne0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hokPhB
          refine ⟨hokPhB.1, ?_, ?_⟩
          · intro lowA lowB aw aqR ra c1 hc3 hra h33 hn33 hne_mid
            have hc1 := List.all_eq_true.mp hokPhB.2 c1 (mem_allCols5 hc3)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
            refine ⟨hc1.1.1, ?_⟩
            have h1 := List.all_eq_true.mp hc1.2 lowA (by cases lowA <;> simp)
            have h2 := List.all_eq_true.mp h1 lowB (by cases lowB <;> simp)
            have h3 := List.all_eq_true.mp h2 aw (by cases aw <;> simp)
            have h4 := List.all_eq_true.mp h3 aqR (by cases aqR <;> simp)
            have h5 := List.all_eq_true.mp h4 ra (by cases ra <;> simp)
            have hguard : ((ra && !c1.hasL) || (is33 && (lowA || lowB || (aqR && aw))) || (!is33 && (lowA == lowB))) = false := by
              clear * - hra h33 hn33; cases ra <;> cases hcl : c1.hasL <;> cases is33 <;> cases lowA <;> cases lowB <;> cases aqR <;> cases aw <;> simp_all
            have hne_b : (mnti_midPoolsI.get (mnti_midPidOf (mnti_edgeIid.get eid) is33 l4 lf lowA aw)).isEmpty = false := by
              cases heq : mnti_midPoolsI.get (mnti_midPidOf (mnti_edgeIid.get eid) is33 l4 lf lowA aw) with
              | nil => exact absurd (by simp [mnti_midNt, decodePoolIMid, heq]) hne_mid
              | cons _ _ => rfl
            simp only [hguard, hne_b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h5
            have hj_eq := bsearchT16_24_sound h5.2
            have hext_lt : (if lowB = true then min (2 - if ra = true then 1 else 0) (4 - (if aw = true then 1 else 0) - (if aqR = true then 1 else 0) - if ra = true then 1 else 0) else 4 - (if aw = true then 1 else 0) - (if aqR = true then 1 else 0) - if ra = true then 1 else 0) < 5 := by
              cases lowB <;> cases aw <;> cases aqR <;> cases ra <;> decide
            have hq_lt : c1.qExt < 2 := by cases c1 <;> decide
            rw [mnti_table, mkFixTableV2_poolAt hc1.1.1]
            exact mnti_checkPhBRunAt_sound h5.2 hext_lt hq_lt h5.1 hc1.1.2 hj_eq
          · intro s hz hlt hrf
            set g := mntiR_gidOf is33 lf l4 r4 s
            obtain ⟨hph, hi_e, hlf_e, hl_e, hr_e, hs_e⟩ := mntiR_decode hlt hl4_le hr4_le hz
            have hg_mem : g ∈ mnti_rTgt.get (cid - 328) := by
              have ht := mnti_tgt_all g hlt
              unfold mnti_checkTgtOne at ht; rw [hph, hi_e, hlf_e, hl_e, hr_e, hs_e] at ht
              have hrf_e : (decide (2 ≤ r4) && ((stripLB s).prev == .st2)) = rf := by
                rw [hrf]; change (decide (2 ≤ r4) && s.prev == .st2) = _; cases s.prev <;> rfl
              simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hrf_e, hcan, List.elem_eq_mem, decide_eq_true_eq] at ht; exact ht
            have h1 := List.all_eq_true.mp hokRTgt g hg_mem; rw [hr_e, hs_e] at h1
            have hne_p : mnti_nodePool (mnti_edgeIid.get eid) g ≠ 0 := fun h0 => by simp [h0] at h1
            simp only [hne_p, ↓reduceIte] at h1
            set kind : Nat := if em_out = 2 then 2 else if em_out = 1 then 1 else 0
            have hkind_le : kind ≤ 2 := by change (if em_out = 2 then 2 else if em_out = 1 then 1 else 0) ≤ 2; split_ifs <;> omega
            have hres := mnti_extByVExt_sound hkind_le hpout_lt h1
            rw [hA] at hres; rw [mnti_table, mkFixTableV2_poolAt hlt]
            have hpp : (stripLB s).prevPrev.hasR = s.prevPrev.hasR := rfl
            have hpR : (stripLB s).prev.hasR = s.prev.hasR := rfl
            have hpL : (stripLB s).prev.hasL = s.prev.hasL := rfl
            have hm' : (stripLB s).merged = s.merged := rfl
            rw [hpp, hpR, hpL, hm'] at hres
            refine ⟨fun h0 => hres.1 (by simp [kind, h0]), fun h1'' => hres.2.1 (by simp [kind, h1'']), fun h2' => hres.2.2 (by simp [kind, h2'])⟩

end Erdos1066.Lower19_72.CertRuleMnti
