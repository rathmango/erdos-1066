module

public import Erdos1066.Lower19_72_CertRule_S3_Chk0
public import Erdos1066.Lower19_72_CertRule_S3_Chk1
public import Erdos1066.Lower19_72_CertRule_S3_Chk2
public import Erdos1066.Lower19_72_CertRule_S3_Chk3

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleS3

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPRun (DP10 State10)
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

private theorem s3_meta_all : ∀ i < 4858, (s3_checkMetaOne) i = true := fun i hi =>
  if h : i < 2244 then
    (if h : i < 1122 then (if h : i < 374 then checkRangeFast_sound s3_meta_chk_0 (by omega) (by omega) else (if h : i < 748 then checkRangeFast_sound s3_meta_chk_1 (by omega) (by omega) else checkRangeFast_sound s3_meta_chk_2 (by omega) (by omega))) else (if h : i < 1496 then checkRangeFast_sound s3_meta_chk_3 (by omega) (by omega) else (if h : i < 1870 then checkRangeFast_sound s3_meta_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_meta_chk_5 (by omega) (by omega))))
  else
    (if h : i < 3366 then (if h : i < 2618 then checkRangeFast_sound s3_meta_chk_6 (by omega) (by omega) else (if h : i < 2992 then checkRangeFast_sound s3_meta_chk_7 (by omega) (by omega) else checkRangeFast_sound s3_meta_chk_8 (by omega) (by omega))) else (if h : i < 4112 then (if h : i < 3739 then checkRangeFast_sound s3_meta_chk_9 (by omega) (by omega) else checkRangeFast_sound s3_meta_chk_10 (by omega) (by omega)) else (if h : i < 4485 then checkRangeFast_sound s3_meta_chk_11 (by omega) (by omega) else checkRangeFast_sound s3_meta_chk_12 (by omega) (by omega))))

private theorem s3_tgt_all : ∀ i < 4858, (s3_checkTgtOne) i = true := fun i hi =>
  (if h : i < 2082 then (if h : i < 694 then checkRangeFast_sound s3_tgt_chk_0 (by omega) (by omega) else (if h : i < 1388 then checkRangeFast_sound s3_tgt_chk_1 (by omega) (by omega) else checkRangeFast_sound s3_tgt_chk_2 (by omega) (by omega))) else (if h : i < 3470 then (if h : i < 2776 then checkRangeFast_sound s3_tgt_chk_3 (by omega) (by omega) else checkRangeFast_sound s3_tgt_chk_4 (by omega) (by omega)) else (if h : i < 4164 then checkRangeFast_sound s3_tgt_chk_5 (by omega) (by omega) else checkRangeFast_sound s3_tgt_chk_6 (by omega) (by omega))))

private theorem s3_outPool_all : ∀ i < 2361, (s3_checkOutPoolOne) i = true := fun i hi =>
  if h : i < 1181 then
    (if h : i < 473 then (if h : i < 237 then checkRangeFast_sound s3_outPool_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_outPool_chk_1 (by omega) (by omega)) else (if h : i < 709 then checkRangeFast_sound s3_outPool_chk_2 (by omega) (by omega) else (if h : i < 945 then checkRangeFast_sound s3_outPool_chk_3 (by omega) (by omega) else checkRangeFast_sound s3_outPool_chk_4 (by omega) (by omega))))
  else
    (if h : i < 1653 then (if h : i < 1417 then checkRangeFast_sound s3_outPool_chk_5 (by omega) (by omega) else checkRangeFast_sound s3_outPool_chk_6 (by omega) (by omega)) else (if h : i < 1889 then checkRangeFast_sound s3_outPool_chk_7 (by omega) (by omega) else (if h : i < 2125 then checkRangeFast_sound s3_outPool_chk_8 (by omega) (by omega) else checkRangeFast_sound s3_outPool_chk_9 (by omega) (by omega))))

private theorem s3_stbl_all : ∀ i < 61, (checkStepTblRow s3_stMap s3_rcps s3_stepTbl s3_Ns) i = true := fun i hi =>
  (if h : i < 27 then (if h : i < 9 then checkRangeFast_sound s3_stbl_chk_0 (by omega) (by omega) else (if h : i < 18 then checkRangeFast_sound s3_stbl_chk_1 (by omega) (by omega) else checkRangeFast_sound s3_stbl_chk_2 (by omega) (by omega))) else (if h : i < 45 then (if h : i < 36 then checkRangeFast_sound s3_stbl_chk_3 (by omega) (by omega) else checkRangeFast_sound s3_stbl_chk_4 (by omega) (by omega)) else (if h : i < 53 then checkRangeFast_sound s3_stbl_chk_5 (by omega) (by omega) else checkRangeFast_sound s3_stbl_chk_6 (by omega) (by omega))))

private theorem s3_extTbl_all : ∀ i < 128, (s3_checkExtTblRow) i = true := fun i hi =>
  (if h : i < 64 then (if h : i < 32 then (if h : i < 16 then checkRangeFast_sound s3_exttbl_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_exttbl_chk_1 (by omega) (by omega)) else (if h : i < 48 then checkRangeFast_sound s3_exttbl_chk_2 (by omega) (by omega) else checkRangeFast_sound s3_exttbl_chk_3 (by omega) (by omega))) else (if h : i < 96 then (if h : i < 80 then checkRangeFast_sound s3_exttbl_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_exttbl_chk_5 (by omega) (by omega)) else (if h : i < 112 then checkRangeFast_sound s3_exttbl_chk_6 (by omega) (by omega) else checkRangeFast_sound s3_exttbl_chk_7 (by omega) (by omega))))

private theorem s3_eo6Tbl_all : ∀ i < 32, (s3_checkExtO6TblRow) i = true := fun i hi =>
  (if h : i < 16 then (if h : i < 8 then checkRangeFast_sound s3_eo6tbl_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_eo6tbl_chk_1 (by omega) (by omega)) else (if h : i < 24 then checkRangeFast_sound s3_eo6tbl_chk_2 (by omega) (by omega) else checkRangeFast_sound s3_eo6tbl_chk_3 (by omega) (by omega)))

private theorem s3_m5Tbl_all : ∀ i < 640, (s3_checkBrM5TblRow) i = true := fun i hi =>
  if h : i < 367 then
    if h : i < 189 then
      if h : i < 84 then
        (if h : i < 42 then (if h : i < 12 then checkRangeFast_sound s3_m5tbl_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_1 (by omega) (by omega)) else (if h : i < 54 then checkRangeFast_sound s3_m5tbl_chk_2 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_3 (by omega) (by omega)))
      else
        (if h : i < 125 then (if h : i < 96 then checkRangeFast_sound s3_m5tbl_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_5 (by omega) (by omega)) else (if h : i < 145 then checkRangeFast_sound s3_m5tbl_chk_6 (by omega) (by omega) else (if h : i < 169 then checkRangeFast_sound s3_m5tbl_chk_7 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_8 (by omega) (by omega))))
    else
      if h : i < 269 then
        (if h : i < 229 then (if h : i < 209 then checkRangeFast_sound s3_m5tbl_chk_9 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_10 (by omega) (by omega)) else (if h : i < 249 then checkRangeFast_sound s3_m5tbl_chk_11 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_12 (by omega) (by omega)))
      else
        (if h : i < 309 then (if h : i < 289 then checkRangeFast_sound s3_m5tbl_chk_13 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_14 (by omega) (by omega)) else (if h : i < 329 then checkRangeFast_sound s3_m5tbl_chk_15 (by omega) (by omega) else (if h : i < 347 then checkRangeFast_sound s3_m5tbl_chk_16 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_17 (by omega) (by omega))))
  else
    if h : i < 514 then
      if h : i < 426 then
        (if h : i < 404 then (if h : i < 385 then checkRangeFast_sound s3_m5tbl_chk_18 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_19 (by omega) (by omega)) else (if h : i < 414 then checkRangeFast_sound s3_m5tbl_chk_20 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_21 (by omega) (by omega)))
      else
        (if h : i < 463 then (if h : i < 445 then checkRangeFast_sound s3_m5tbl_chk_22 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_23 (by omega) (by omega)) else (if h : i < 481 then checkRangeFast_sound s3_m5tbl_chk_24 (by omega) (by omega) else (if h : i < 497 then checkRangeFast_sound s3_m5tbl_chk_25 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_26 (by omega) (by omega))))
    else
      if h : i < 583 then
        (if h : i < 543 then (if h : i < 527 then checkRangeFast_sound s3_m5tbl_chk_27 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_28 (by omega) (by omega)) else (if h : i < 553 then checkRangeFast_sound s3_m5tbl_chk_29 (by omega) (by omega) else (if h : i < 568 then checkRangeFast_sound s3_m5tbl_chk_30 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_31 (by omega) (by omega))))
      else
        (if h : i < 607 then (if h : i < 593 then checkRangeFast_sound s3_m5tbl_chk_32 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_33 (by omega) (by omega)) else (if h : i < 621 then checkRangeFast_sound s3_m5tbl_chk_34 (by omega) (by omega) else (if h : i < 631 then checkRangeFast_sound s3_m5tbl_chk_35 (by omega) (by omega) else checkRangeFast_sound s3_m5tbl_chk_36 (by omega) (by omega))))

private theorem s3_phATbl_all : ∀ i < 80, (s3_checkPhATblRow) i = true := fun i hi =>
  (if h : i < 40 then (if h : i < 20 then (if h : i < 10 then checkRangeFast_sound s3_phATbl_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_phATbl_chk_1 (by omega) (by omega)) else (if h : i < 30 then checkRangeFast_sound s3_phATbl_chk_2 (by omega) (by omega) else checkRangeFast_sound s3_phATbl_chk_3 (by omega) (by omega))) else (if h : i < 60 then (if h : i < 50 then checkRangeFast_sound s3_phATbl_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_phATbl_chk_5 (by omega) (by omega)) else (if h : i < 70 then checkRangeFast_sound s3_phATbl_chk_6 (by omega) (by omega) else checkRangeFast_sound s3_phATbl_chk_7 (by omega) (by omega))))

private theorem s3_phBRTbl_all : ∀ i < 160, (s3_checkPhBRTblRow) i = true := fun i hi =>
  if h : i < 80 then
    (if h : i < 40 then (if h : i < 20 then (if h : i < 10 then checkRangeFast_sound s3_phBRTbl_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_phBRTbl_chk_1 (by omega) (by omega)) else (if h : i < 30 then checkRangeFast_sound s3_phBRTbl_chk_2 (by omega) (by omega) else checkRangeFast_sound s3_phBRTbl_chk_3 (by omega) (by omega))) else (if h : i < 60 then (if h : i < 50 then checkRangeFast_sound s3_phBRTbl_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_phBRTbl_chk_5 (by omega) (by omega)) else (if h : i < 70 then checkRangeFast_sound s3_phBRTbl_chk_6 (by omega) (by omega) else checkRangeFast_sound s3_phBRTbl_chk_7 (by omega) (by omega))))
  else
    (if h : i < 120 then (if h : i < 100 then (if h : i < 90 then checkRangeFast_sound s3_phBRTbl_chk_8 (by omega) (by omega) else checkRangeFast_sound s3_phBRTbl_chk_9 (by omega) (by omega)) else (if h : i < 110 then checkRangeFast_sound s3_phBRTbl_chk_10 (by omega) (by omega) else checkRangeFast_sound s3_phBRTbl_chk_11 (by omega) (by omega))) else (if h : i < 140 then (if h : i < 130 then checkRangeFast_sound s3_phBRTbl_chk_12 (by omega) (by omega) else checkRangeFast_sound s3_phBRTbl_chk_13 (by omega) (by omega)) else (if h : i < 150 then checkRangeFast_sound s3_phBRTbl_chk_14 (by omega) (by omega) else checkRangeFast_sound s3_phBRTbl_chk_15 (by omega) (by omega))))

private theorem s3_vst_all : ∀ i < 70293, (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) i = true := fun i hi =>
  if h : i < 28958 then
    if h : i < 12074 then
      if h : i < 6651 then
        if h : i < 2997 then
          if h : i < 1126 then
            if h : i < 514 then
              if h : i < 293 then
                (if h : i < 92 then (if h : i < 44 then checkRangeFast_sound s3_vst_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_1 (by omega) (by omega)) else (if h : i < 145 then checkRangeFast_sound s3_vst_chk_2 (by omega) (by omega) else (if h : i < 218 then checkRangeFast_sound s3_vst_chk_3 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_4 (by omega) (by omega))))
              else
                (if h : i < 405 then (if h : i < 334 then checkRangeFast_sound s3_vst_chk_5 (by omega) (by omega) else (if h : i < 367 then checkRangeFast_sound s3_vst_chk_6 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_7 (by omega) (by omega))) else (if h : i < 452 then checkRangeFast_sound s3_vst_chk_8 (by omega) (by omega) else (if h : i < 482 then checkRangeFast_sound s3_vst_chk_9 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_10 (by omega) (by omega))))
            else
              if h : i < 778 then
                (if h : i < 606 then (if h : i < 553 then checkRangeFast_sound s3_vst_chk_11 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_12 (by omega) (by omega)) else (if h : i < 648 then checkRangeFast_sound s3_vst_chk_13 (by omega) (by omega) else (if h : i < 718 then checkRangeFast_sound s3_vst_chk_14 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_15 (by omega) (by omega))))
              else
                (if h : i < 939 then (if h : i < 818 then checkRangeFast_sound s3_vst_chk_16 (by omega) (by omega) else (if h : i < 881 then checkRangeFast_sound s3_vst_chk_17 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_18 (by omega) (by omega))) else (if h : i < 1026 then checkRangeFast_sound s3_vst_chk_19 (by omega) (by omega) else (if h : i < 1085 then checkRangeFast_sound s3_vst_chk_20 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_21 (by omega) (by omega))))
          else
            if h : i < 1981 then
              if h : i < 1534 then
                (if h : i < 1307 then (if h : i < 1175 then checkRangeFast_sound s3_vst_chk_22 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_23 (by omega) (by omega)) else (if h : i < 1374 then checkRangeFast_sound s3_vst_chk_24 (by omega) (by omega) else (if h : i < 1449 then checkRangeFast_sound s3_vst_chk_25 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_26 (by omega) (by omega))))
              else
                (if h : i < 1761 then (if h : i < 1583 then checkRangeFast_sound s3_vst_chk_27 (by omega) (by omega) else (if h : i < 1645 then checkRangeFast_sound s3_vst_chk_28 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_29 (by omega) (by omega))) else (if h : i < 1844 then checkRangeFast_sound s3_vst_chk_30 (by omega) (by omega) else (if h : i < 1912 then checkRangeFast_sound s3_vst_chk_31 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_32 (by omega) (by omega))))
            else
              if h : i < 2404 then
                (if h : i < 2187 then (if h : i < 2055 then checkRangeFast_sound s3_vst_chk_33 (by omega) (by omega) else (if h : i < 2139 then checkRangeFast_sound s3_vst_chk_34 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_35 (by omega) (by omega))) else (if h : i < 2236 then checkRangeFast_sound s3_vst_chk_36 (by omega) (by omega) else (if h : i < 2300 then checkRangeFast_sound s3_vst_chk_37 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_38 (by omega) (by omega))))
              else
                (if h : i < 2697 then (if h : i < 2496 then checkRangeFast_sound s3_vst_chk_39 (by omega) (by omega) else (if h : i < 2581 then checkRangeFast_sound s3_vst_chk_40 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_41 (by omega) (by omega))) else (if h : i < 2809 then checkRangeFast_sound s3_vst_chk_42 (by omega) (by omega) else (if h : i < 2918 then checkRangeFast_sound s3_vst_chk_43 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_44 (by omega) (by omega))))
        else
          if h : i < 5486 then
            if h : i < 3965 then
              if h : i < 3379 then
                (if h : i < 3145 then (if h : i < 3056 then checkRangeFast_sound s3_vst_chk_45 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_46 (by omega) (by omega)) else (if h : i < 3221 then checkRangeFast_sound s3_vst_chk_47 (by omega) (by omega) else (if h : i < 3289 then checkRangeFast_sound s3_vst_chk_48 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_49 (by omega) (by omega))))
              else
                (if h : i < 3613 then (if h : i < 3465 then checkRangeFast_sound s3_vst_chk_50 (by omega) (by omega) else (if h : i < 3542 then checkRangeFast_sound s3_vst_chk_51 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_52 (by omega) (by omega))) else (if h : i < 3724 then checkRangeFast_sound s3_vst_chk_53 (by omega) (by omega) else (if h : i < 3867 then checkRangeFast_sound s3_vst_chk_54 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_55 (by omega) (by omega))))
            else
              if h : i < 4809 then
                (if h : i < 4172 then (if h : i < 4057 then checkRangeFast_sound s3_vst_chk_56 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_57 (by omega) (by omega)) else (if h : i < 4482 then checkRangeFast_sound s3_vst_chk_58 (by omega) (by omega) else (if h : i < 4635 then checkRangeFast_sound s3_vst_chk_59 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_60 (by omega) (by omega))))
              else
                (if h : i < 5107 then (if h : i < 4895 then checkRangeFast_sound s3_vst_chk_61 (by omega) (by omega) else (if h : i < 5019 then checkRangeFast_sound s3_vst_chk_62 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_63 (by omega) (by omega))) else (if h : i < 5209 then checkRangeFast_sound s3_vst_chk_64 (by omega) (by omega) else (if h : i < 5349 then checkRangeFast_sound s3_vst_chk_65 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_66 (by omega) (by omega))))
          else
            if h : i < 6094 then
              if h : i < 5851 then
                (if h : i < 5727 then (if h : i < 5671 then checkRangeFast_sound s3_vst_chk_67 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_68 (by omega) (by omega)) else (if h : i < 5787 then checkRangeFast_sound s3_vst_chk_69 (by omega) (by omega) else (if h : i < 5817 then checkRangeFast_sound s3_vst_chk_70 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_71 (by omega) (by omega))))
              else
                (if h : i < 5953 then (if h : i < 5885 then checkRangeFast_sound s3_vst_chk_72 (by omega) (by omega) else (if h : i < 5915 then checkRangeFast_sound s3_vst_chk_73 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_74 (by omega) (by omega))) else (if h : i < 5995 then checkRangeFast_sound s3_vst_chk_75 (by omega) (by omega) else (if h : i < 6024 then checkRangeFast_sound s3_vst_chk_76 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_77 (by omega) (by omega))))
            else
              if h : i < 6344 then
                (if h : i < 6240 then (if h : i < 6141 then checkRangeFast_sound s3_vst_chk_78 (by omega) (by omega) else (if h : i < 6189 then checkRangeFast_sound s3_vst_chk_79 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_80 (by omega) (by omega))) else (if h : i < 6278 then checkRangeFast_sound s3_vst_chk_81 (by omega) (by omega) else (if h : i < 6305 then checkRangeFast_sound s3_vst_chk_82 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_83 (by omega) (by omega))))
              else
                (if h : i < 6475 then (if h : i < 6373 then checkRangeFast_sound s3_vst_chk_84 (by omega) (by omega) else (if h : i < 6417 then checkRangeFast_sound s3_vst_chk_85 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_86 (by omega) (by omega))) else (if h : i < 6544 then checkRangeFast_sound s3_vst_chk_87 (by omega) (by omega) else (if h : i < 6603 then checkRangeFast_sound s3_vst_chk_88 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_89 (by omega) (by omega))))
      else
        if h : i < 9143 then
          if h : i < 7822 then
            if h : i < 7158 then
              if h : i < 6890 then
                (if h : i < 6762 then (if h : i < 6710 then checkRangeFast_sound s3_vst_chk_90 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_91 (by omega) (by omega)) else (if h : i < 6804 then checkRangeFast_sound s3_vst_chk_92 (by omega) (by omega) else (if h : i < 6860 then checkRangeFast_sound s3_vst_chk_93 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_94 (by omega) (by omega))))
              else
                (if h : i < 7011 then (if h : i < 6931 then checkRangeFast_sound s3_vst_chk_95 (by omega) (by omega) else (if h : i < 6973 then checkRangeFast_sound s3_vst_chk_96 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_97 (by omega) (by omega))) else (if h : i < 7081 then checkRangeFast_sound s3_vst_chk_98 (by omega) (by omega) else (if h : i < 7119 then checkRangeFast_sound s3_vst_chk_99 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_100 (by omega) (by omega))))
            else
              if h : i < 7477 then
                (if h : i < 7257 then (if h : i < 7199 then checkRangeFast_sound s3_vst_chk_101 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_102 (by omega) (by omega)) else (if h : i < 7340 then checkRangeFast_sound s3_vst_chk_103 (by omega) (by omega) else (if h : i < 7401 then checkRangeFast_sound s3_vst_chk_104 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_105 (by omega) (by omega))))
              else
                (if h : i < 7626 then (if h : i < 7543 then checkRangeFast_sound s3_vst_chk_106 (by omega) (by omega) else (if h : i < 7570 then checkRangeFast_sound s3_vst_chk_107 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_108 (by omega) (by omega))) else (if h : i < 7700 then checkRangeFast_sound s3_vst_chk_109 (by omega) (by omega) else (if h : i < 7764 then checkRangeFast_sound s3_vst_chk_110 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_111 (by omega) (by omega))))
          else
            if h : i < 8520 then
              if h : i < 8058 then
                (if h : i < 7925 then (if h : i < 7873 then checkRangeFast_sound s3_vst_chk_112 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_113 (by omega) (by omega)) else (if h : i < 7974 then checkRangeFast_sound s3_vst_chk_114 (by omega) (by omega) else (if h : i < 8025 then checkRangeFast_sound s3_vst_chk_115 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_116 (by omega) (by omega))))
              else
                (if h : i < 8296 then (if h : i < 8125 then checkRangeFast_sound s3_vst_chk_117 (by omega) (by omega) else (if h : i < 8245 then checkRangeFast_sound s3_vst_chk_118 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_119 (by omega) (by omega))) else (if h : i < 8375 then checkRangeFast_sound s3_vst_chk_120 (by omega) (by omega) else (if h : i < 8433 then checkRangeFast_sound s3_vst_chk_121 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_122 (by omega) (by omega))))
            else
              if h : i < 8725 then
                (if h : i < 8635 then (if h : i < 8581 then checkRangeFast_sound s3_vst_chk_123 (by omega) (by omega) else (if h : i < 8601 then checkRangeFast_sound s3_vst_chk_124 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_125 (by omega) (by omega))) else (if h : i < 8672 then checkRangeFast_sound s3_vst_chk_126 (by omega) (by omega) else (if h : i < 8702 then checkRangeFast_sound s3_vst_chk_127 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_128 (by omega) (by omega))))
              else
                (if h : i < 8902 then (if h : i < 8765 then checkRangeFast_sound s3_vst_chk_129 (by omega) (by omega) else (if h : i < 8818 then checkRangeFast_sound s3_vst_chk_130 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_131 (by omega) (by omega))) else (if h : i < 9005 then checkRangeFast_sound s3_vst_chk_132 (by omega) (by omega) else (if h : i < 9093 then checkRangeFast_sound s3_vst_chk_133 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_134 (by omega) (by omega))))
        else
          if h : i < 10445 then
            if h : i < 9685 then
              if h : i < 9377 then
                (if h : i < 9219 then (if h : i < 9187 then checkRangeFast_sound s3_vst_chk_135 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_136 (by omega) (by omega)) else (if h : i < 9247 then checkRangeFast_sound s3_vst_chk_137 (by omega) (by omega) else (if h : i < 9309 then checkRangeFast_sound s3_vst_chk_138 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_139 (by omega) (by omega))))
              else
                (if h : i < 9512 then (if h : i < 9438 then checkRangeFast_sound s3_vst_chk_140 (by omega) (by omega) else (if h : i < 9472 then checkRangeFast_sound s3_vst_chk_141 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_142 (by omega) (by omega))) else (if h : i < 9559 then checkRangeFast_sound s3_vst_chk_143 (by omega) (by omega) else (if h : i < 9629 then checkRangeFast_sound s3_vst_chk_144 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_145 (by omega) (by omega))))
            else
              if h : i < 10053 then
                (if h : i < 9866 then (if h : i < 9746 then checkRangeFast_sound s3_vst_chk_146 (by omega) (by omega) else (if h : i < 9794 then checkRangeFast_sound s3_vst_chk_147 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_148 (by omega) (by omega))) else (if h : i < 9932 then checkRangeFast_sound s3_vst_chk_149 (by omega) (by omega) else (if h : i < 9978 then checkRangeFast_sound s3_vst_chk_150 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_151 (by omega) (by omega))))
              else
                (if h : i < 10246 then (if h : i < 10102 then checkRangeFast_sound s3_vst_chk_152 (by omega) (by omega) else (if h : i < 10162 then checkRangeFast_sound s3_vst_chk_153 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_154 (by omega) (by omega))) else (if h : i < 10305 then checkRangeFast_sound s3_vst_chk_155 (by omega) (by omega) else (if h : i < 10365 then checkRangeFast_sound s3_vst_chk_156 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_157 (by omega) (by omega))))
          else
            if h : i < 11223 then
              if h : i < 10775 then
                (if h : i < 10576 then (if h : i < 10500 then checkRangeFast_sound s3_vst_chk_158 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_159 (by omega) (by omega)) else (if h : i < 10644 then checkRangeFast_sound s3_vst_chk_160 (by omega) (by omega) else (if h : i < 10704 then checkRangeFast_sound s3_vst_chk_161 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_162 (by omega) (by omega))))
              else
                (if h : i < 11015 then (if h : i < 10855 then checkRangeFast_sound s3_vst_chk_163 (by omega) (by omega) else (if h : i < 10939 then checkRangeFast_sound s3_vst_chk_164 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_165 (by omega) (by omega))) else (if h : i < 11048 then checkRangeFast_sound s3_vst_chk_166 (by omega) (by omega) else (if h : i < 11157 then checkRangeFast_sound s3_vst_chk_167 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_168 (by omega) (by omega))))
            else
              if h : i < 11666 then
                (if h : i < 11404 then (if h : i < 11293 then checkRangeFast_sound s3_vst_chk_169 (by omega) (by omega) else (if h : i < 11359 then checkRangeFast_sound s3_vst_chk_170 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_171 (by omega) (by omega))) else (if h : i < 11523 then checkRangeFast_sound s3_vst_chk_172 (by omega) (by omega) else (if h : i < 11608 then checkRangeFast_sound s3_vst_chk_173 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_174 (by omega) (by omega))))
              else
                (if h : i < 11859 then (if h : i < 11721 then checkRangeFast_sound s3_vst_chk_175 (by omega) (by omega) else (if h : i < 11793 then checkRangeFast_sound s3_vst_chk_176 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_177 (by omega) (by omega))) else (if h : i < 11933 then checkRangeFast_sound s3_vst_chk_178 (by omega) (by omega) else (if h : i < 12011 then checkRangeFast_sound s3_vst_chk_179 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_180 (by omega) (by omega))))
    else
      if h : i < 20641 then
        if h : i < 15573 then
          if h : i < 13457 then
            if h : i < 12688 then
              if h : i < 12329 then
                (if h : i < 12197 then (if h : i < 12134 then checkRangeFast_sound s3_vst_chk_181 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_182 (by omega) (by omega)) else (if h : i < 12249 then checkRangeFast_sound s3_vst_chk_183 (by omega) (by omega) else (if h : i < 12285 then checkRangeFast_sound s3_vst_chk_184 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_185 (by omega) (by omega))))
              else
                (if h : i < 12519 then (if h : i < 12411 then checkRangeFast_sound s3_vst_chk_186 (by omega) (by omega) else (if h : i < 12462 then checkRangeFast_sound s3_vst_chk_187 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_188 (by omega) (by omega))) else (if h : i < 12561 then checkRangeFast_sound s3_vst_chk_189 (by omega) (by omega) else (if h : i < 12604 then checkRangeFast_sound s3_vst_chk_190 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_191 (by omega) (by omega))))
            else
              if h : i < 12973 then
                (if h : i < 12795 then (if h : i < 12738 then checkRangeFast_sound s3_vst_chk_192 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_193 (by omega) (by omega)) else (if h : i < 12859 then checkRangeFast_sound s3_vst_chk_194 (by omega) (by omega) else (if h : i < 12914 then checkRangeFast_sound s3_vst_chk_195 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_196 (by omega) (by omega))))
              else
                (if h : i < 13237 then (if h : i < 13027 then checkRangeFast_sound s3_vst_chk_197 (by omega) (by omega) else (if h : i < 13100 then checkRangeFast_sound s3_vst_chk_198 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_199 (by omega) (by omega))) else (if h : i < 13326 then checkRangeFast_sound s3_vst_chk_200 (by omega) (by omega) else (if h : i < 13394 then checkRangeFast_sound s3_vst_chk_201 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_202 (by omega) (by omega))))
          else
            if h : i < 14339 then
              if h : i < 13772 then
                (if h : i < 13566 then (if h : i < 13532 then checkRangeFast_sound s3_vst_chk_203 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_204 (by omega) (by omega)) else (if h : i < 13619 then checkRangeFast_sound s3_vst_chk_205 (by omega) (by omega) else (if h : i < 13690 then checkRangeFast_sound s3_vst_chk_206 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_207 (by omega) (by omega))))
              else
                (if h : i < 14053 then (if h : i < 13874 then checkRangeFast_sound s3_vst_chk_208 (by omega) (by omega) else (if h : i < 13955 then checkRangeFast_sound s3_vst_chk_209 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_210 (by omega) (by omega))) else (if h : i < 14146 then checkRangeFast_sound s3_vst_chk_211 (by omega) (by omega) else (if h : i < 14241 then checkRangeFast_sound s3_vst_chk_212 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_213 (by omega) (by omega))))
            else
              if h : i < 14926 then
                (if h : i < 14641 then (if h : i < 14435 then checkRangeFast_sound s3_vst_chk_214 (by omega) (by omega) else (if h : i < 14535 then checkRangeFast_sound s3_vst_chk_215 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_216 (by omega) (by omega))) else (if h : i < 14766 then checkRangeFast_sound s3_vst_chk_217 (by omega) (by omega) else (if h : i < 14857 then checkRangeFast_sound s3_vst_chk_218 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_219 (by omega) (by omega))))
              else
                (if h : i < 15258 then (if h : i < 15033 then checkRangeFast_sound s3_vst_chk_220 (by omega) (by omega) else (if h : i < 15144 then checkRangeFast_sound s3_vst_chk_221 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_222 (by omega) (by omega))) else (if h : i < 15382 then checkRangeFast_sound s3_vst_chk_223 (by omega) (by omega) else (if h : i < 15493 then checkRangeFast_sound s3_vst_chk_224 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_225 (by omega) (by omega))))
        else
          if h : i < 18436 then
            if h : i < 16932 then
              if h : i < 16258 then
                (if h : i < 15728 then (if h : i < 15641 then checkRangeFast_sound s3_vst_chk_226 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_227 (by omega) (by omega)) else (if h : i < 15810 then checkRangeFast_sound s3_vst_chk_228 (by omega) (by omega) else (if h : i < 15962 then checkRangeFast_sound s3_vst_chk_229 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_230 (by omega) (by omega))))
              else
                (if h : i < 16680 then (if h : i < 16405 then checkRangeFast_sound s3_vst_chk_231 (by omega) (by omega) else (if h : i < 16537 then checkRangeFast_sound s3_vst_chk_232 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_233 (by omega) (by omega))) else (if h : i < 16776 then checkRangeFast_sound s3_vst_chk_234 (by omega) (by omega) else (if h : i < 16850 then checkRangeFast_sound s3_vst_chk_235 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_236 (by omega) (by omega))))
            else
              if h : i < 17539 then
                (if h : i < 17220 then (if h : i < 17061 then checkRangeFast_sound s3_vst_chk_237 (by omega) (by omega) else (if h : i < 17147 then checkRangeFast_sound s3_vst_chk_238 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_239 (by omega) (by omega))) else (if h : i < 17302 then checkRangeFast_sound s3_vst_chk_240 (by omega) (by omega) else (if h : i < 17435 then checkRangeFast_sound s3_vst_chk_241 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_242 (by omega) (by omega))))
              else
                (if h : i < 17842 then (if h : i < 17660 then checkRangeFast_sound s3_vst_chk_243 (by omega) (by omega) else (if h : i < 17754 then checkRangeFast_sound s3_vst_chk_244 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_245 (by omega) (by omega))) else (if h : i < 17973 then checkRangeFast_sound s3_vst_chk_246 (by omega) (by omega) else (if h : i < 18274 then checkRangeFast_sound s3_vst_chk_247 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_248 (by omega) (by omega))))
          else
            if h : i < 19609 then
              if h : i < 19013 then
                (if h : i < 18639 then (if h : i < 18529 then checkRangeFast_sound s3_vst_chk_249 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_250 (by omega) (by omega)) else (if h : i < 18745 then checkRangeFast_sound s3_vst_chk_251 (by omega) (by omega) else (if h : i < 18893 then checkRangeFast_sound s3_vst_chk_252 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_253 (by omega) (by omega))))
              else
                (if h : i < 19326 then (if h : i < 19175 then checkRangeFast_sound s3_vst_chk_254 (by omega) (by omega) else (if h : i < 19251 then checkRangeFast_sound s3_vst_chk_255 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_256 (by omega) (by omega))) else (if h : i < 19425 then checkRangeFast_sound s3_vst_chk_257 (by omega) (by omega) else (if h : i < 19525 then checkRangeFast_sound s3_vst_chk_258 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_259 (by omega) (by omega))))
            else
              if h : i < 20130 then
                (if h : i < 19859 then (if h : i < 19703 then checkRangeFast_sound s3_vst_chk_260 (by omega) (by omega) else (if h : i < 19780 then checkRangeFast_sound s3_vst_chk_261 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_262 (by omega) (by omega))) else (if h : i < 19948 then checkRangeFast_sound s3_vst_chk_263 (by omega) (by omega) else (if h : i < 20065 then checkRangeFast_sound s3_vst_chk_264 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_265 (by omega) (by omega))))
              else
                (if h : i < 20403 then (if h : i < 20223 then checkRangeFast_sound s3_vst_chk_266 (by omega) (by omega) else (if h : i < 20308 then checkRangeFast_sound s3_vst_chk_267 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_268 (by omega) (by omega))) else (if h : i < 20486 then checkRangeFast_sound s3_vst_chk_269 (by omega) (by omega) else (if h : i < 20588 then checkRangeFast_sound s3_vst_chk_270 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_271 (by omega) (by omega))))
      else
        if h : i < 25101 then
          if h : i < 23055 then
            if h : i < 21549 then
              if h : i < 21017 then
                (if h : i < 20812 then (if h : i < 20755 then checkRangeFast_sound s3_vst_chk_272 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_273 (by omega) (by omega)) else (if h : i < 20872 then checkRangeFast_sound s3_vst_chk_274 (by omega) (by omega) else (if h : i < 20953 then checkRangeFast_sound s3_vst_chk_275 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_276 (by omega) (by omega))))
              else
                (if h : i < 21267 then (if h : i < 21100 then checkRangeFast_sound s3_vst_chk_277 (by omega) (by omega) else (if h : i < 21189 then checkRangeFast_sound s3_vst_chk_278 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_279 (by omega) (by omega))) else (if h : i < 21336 then checkRangeFast_sound s3_vst_chk_280 (by omega) (by omega) else (if h : i < 21471 then checkRangeFast_sound s3_vst_chk_281 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_282 (by omega) (by omega))))
            else
              if h : i < 22169 then
                (if h : i < 21801 then (if h : i < 21660 then checkRangeFast_sound s3_vst_chk_283 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_284 (by omega) (by omega)) else (if h : i < 21917 then checkRangeFast_sound s3_vst_chk_285 (by omega) (by omega) else (if h : i < 22041 then checkRangeFast_sound s3_vst_chk_286 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_287 (by omega) (by omega))))
              else
                (if h : i < 22519 then (if h : i < 22291 then checkRangeFast_sound s3_vst_chk_288 (by omega) (by omega) else (if h : i < 22406 then checkRangeFast_sound s3_vst_chk_289 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_290 (by omega) (by omega))) else (if h : i < 22736 then checkRangeFast_sound s3_vst_chk_291 (by omega) (by omega) else (if h : i < 22922 then checkRangeFast_sound s3_vst_chk_292 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_293 (by omega) (by omega))))
          else
            if h : i < 24132 then
              if h : i < 23643 then
                (if h : i < 23399 then (if h : i < 23223 then checkRangeFast_sound s3_vst_chk_294 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_295 (by omega) (by omega)) else (if h : i < 23480 then checkRangeFast_sound s3_vst_chk_296 (by omega) (by omega) else (if h : i < 23551 then checkRangeFast_sound s3_vst_chk_297 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_298 (by omega) (by omega))))
              else
                (if h : i < 23892 then (if h : i < 23716 then checkRangeFast_sound s3_vst_chk_299 (by omega) (by omega) else (if h : i < 23777 then checkRangeFast_sound s3_vst_chk_300 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_301 (by omega) (by omega))) else (if h : i < 23971 then checkRangeFast_sound s3_vst_chk_302 (by omega) (by omega) else (if h : i < 24040 then checkRangeFast_sound s3_vst_chk_303 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_304 (by omega) (by omega))))
            else
              if h : i < 24660 then
                (if h : i < 24354 then (if h : i < 24228 then checkRangeFast_sound s3_vst_chk_305 (by omega) (by omega) else (if h : i < 24295 then checkRangeFast_sound s3_vst_chk_306 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_307 (by omega) (by omega))) else (if h : i < 24407 then checkRangeFast_sound s3_vst_chk_308 (by omega) (by omega) else (if h : i < 24554 then checkRangeFast_sound s3_vst_chk_309 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_310 (by omega) (by omega))))
              else
                (if h : i < 24924 then (if h : i < 24754 then checkRangeFast_sound s3_vst_chk_311 (by omega) (by omega) else (if h : i < 24862 then checkRangeFast_sound s3_vst_chk_312 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_313 (by omega) (by omega))) else (if h : i < 24990 then checkRangeFast_sound s3_vst_chk_314 (by omega) (by omega) else (if h : i < 25061 then checkRangeFast_sound s3_vst_chk_315 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_316 (by omega) (by omega))))
        else
          if h : i < 27057 then
            if h : i < 25930 then
              if h : i < 25480 then
                (if h : i < 25195 then (if h : i < 25142 then checkRangeFast_sound s3_vst_chk_317 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_318 (by omega) (by omega)) else (if h : i < 25337 then checkRangeFast_sound s3_vst_chk_319 (by omega) (by omega) else (if h : i < 25439 then checkRangeFast_sound s3_vst_chk_320 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_321 (by omega) (by omega))))
              else
                (if h : i < 25705 then (if h : i < 25564 then checkRangeFast_sound s3_vst_chk_322 (by omega) (by omega) else (if h : i < 25619 then checkRangeFast_sound s3_vst_chk_323 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_324 (by omega) (by omega))) else (if h : i < 25777 then checkRangeFast_sound s3_vst_chk_325 (by omega) (by omega) else (if h : i < 25849 then checkRangeFast_sound s3_vst_chk_326 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_327 (by omega) (by omega))))
            else
              if h : i < 26477 then
                (if h : i < 26201 then (if h : i < 26005 then checkRangeFast_sound s3_vst_chk_328 (by omega) (by omega) else (if h : i < 26073 then checkRangeFast_sound s3_vst_chk_329 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_330 (by omega) (by omega))) else (if h : i < 26285 then checkRangeFast_sound s3_vst_chk_331 (by omega) (by omega) else (if h : i < 26371 then checkRangeFast_sound s3_vst_chk_332 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_333 (by omega) (by omega))))
              else
                (if h : i < 26776 then (if h : i < 26580 then checkRangeFast_sound s3_vst_chk_334 (by omega) (by omega) else (if h : i < 26672 then checkRangeFast_sound s3_vst_chk_335 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_336 (by omega) (by omega))) else (if h : i < 26879 then checkRangeFast_sound s3_vst_chk_337 (by omega) (by omega) else (if h : i < 26965 then checkRangeFast_sound s3_vst_chk_338 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_339 (by omega) (by omega))))
          else
            if h : i < 27809 then
              if h : i < 27403 then
                (if h : i < 27193 then (if h : i < 27142 then checkRangeFast_sound s3_vst_chk_340 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_341 (by omega) (by omega)) else (if h : i < 27240 then checkRangeFast_sound s3_vst_chk_342 (by omega) (by omega) else (if h : i < 27331 then checkRangeFast_sound s3_vst_chk_343 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_344 (by omega) (by omega))))
              else
                (if h : i < 27595 then (if h : i < 27470 then checkRangeFast_sound s3_vst_chk_345 (by omega) (by omega) else (if h : i < 27531 then checkRangeFast_sound s3_vst_chk_346 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_347 (by omega) (by omega))) else (if h : i < 27667 then checkRangeFast_sound s3_vst_chk_348 (by omega) (by omega) else (if h : i < 27723 then checkRangeFast_sound s3_vst_chk_349 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_350 (by omega) (by omega))))
            else
              if h : i < 28407 then
                (if h : i < 28108 then (if h : i < 27923 then checkRangeFast_sound s3_vst_chk_351 (by omega) (by omega) else (if h : i < 28040 then checkRangeFast_sound s3_vst_chk_352 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_353 (by omega) (by omega))) else (if h : i < 28204 then checkRangeFast_sound s3_vst_chk_354 (by omega) (by omega) else (if h : i < 28293 then checkRangeFast_sound s3_vst_chk_355 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_356 (by omega) (by omega))))
              else
                (if h : i < 28632 then (if h : i < 28503 then checkRangeFast_sound s3_vst_chk_357 (by omega) (by omega) else (if h : i < 28545 then checkRangeFast_sound s3_vst_chk_358 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_359 (by omega) (by omega))) else (if h : i < 28733 then checkRangeFast_sound s3_vst_chk_360 (by omega) (by omega) else (if h : i < 28834 then checkRangeFast_sound s3_vst_chk_361 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_362 (by omega) (by omega))))
  else
    if h : i < 49091 then
      if h : i < 37978 then
        if h : i < 33806 then
          if h : i < 31668 then
            if h : i < 30253 then
              if h : i < 29504 then
                (if h : i < 29155 then (if h : i < 29054 then checkRangeFast_sound s3_vst_chk_363 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_364 (by omega) (by omega)) else (if h : i < 29281 then checkRangeFast_sound s3_vst_chk_365 (by omega) (by omega) else (if h : i < 29399 then checkRangeFast_sound s3_vst_chk_366 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_367 (by omega) (by omega))))
              else
                (if h : i < 29879 then (if h : i < 29623 then checkRangeFast_sound s3_vst_chk_368 (by omega) (by omega) else (if h : i < 29746 then checkRangeFast_sound s3_vst_chk_369 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_370 (by omega) (by omega))) else (if h : i < 30006 then checkRangeFast_sound s3_vst_chk_371 (by omega) (by omega) else (if h : i < 30132 then checkRangeFast_sound s3_vst_chk_372 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_373 (by omega) (by omega))))
            else
              if h : i < 30980 then
                (if h : i < 30468 then (if h : i < 30379 then checkRangeFast_sound s3_vst_chk_374 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_375 (by omega) (by omega)) else (if h : i < 30561 then checkRangeFast_sound s3_vst_chk_376 (by omega) (by omega) else (if h : i < 30825 then checkRangeFast_sound s3_vst_chk_377 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_378 (by omega) (by omega))))
              else
                (if h : i < 31362 then (if h : i < 31146 then checkRangeFast_sound s3_vst_chk_379 (by omega) (by omega) else (if h : i < 31246 then checkRangeFast_sound s3_vst_chk_380 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_381 (by omega) (by omega))) else (if h : i < 31446 then checkRangeFast_sound s3_vst_chk_382 (by omega) (by omega) else (if h : i < 31550 then checkRangeFast_sound s3_vst_chk_383 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_384 (by omega) (by omega))))
          else
            if h : i < 32874 then
              if h : i < 32467 then
                (if h : i < 31970 then (if h : i < 31776 then checkRangeFast_sound s3_vst_chk_385 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_386 (by omega) (by omega)) else (if h : i < 32173 then checkRangeFast_sound s3_vst_chk_387 (by omega) (by omega) else (if h : i < 32304 then checkRangeFast_sound s3_vst_chk_388 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_389 (by omega) (by omega))))
              else
                (if h : i < 32697 then (if h : i < 32590 then checkRangeFast_sound s3_vst_chk_390 (by omega) (by omega) else (if h : i < 32638 then checkRangeFast_sound s3_vst_chk_391 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_392 (by omega) (by omega))) else (if h : i < 32753 then checkRangeFast_sound s3_vst_chk_393 (by omega) (by omega) else (if h : i < 32808 then checkRangeFast_sound s3_vst_chk_394 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_395 (by omega) (by omega))))
            else
              if h : i < 33313 then
                (if h : i < 33047 then (if h : i < 32933 then checkRangeFast_sound s3_vst_chk_396 (by omega) (by omega) else (if h : i < 32978 then checkRangeFast_sound s3_vst_chk_397 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_398 (by omega) (by omega))) else (if h : i < 33126 then checkRangeFast_sound s3_vst_chk_399 (by omega) (by omega) else (if h : i < 33232 then checkRangeFast_sound s3_vst_chk_400 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_401 (by omega) (by omega))))
              else
                (if h : i < 33541 then (if h : i < 33386 then checkRangeFast_sound s3_vst_chk_402 (by omega) (by omega) else (if h : i < 33434 then checkRangeFast_sound s3_vst_chk_403 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_404 (by omega) (by omega))) else (if h : i < 33609 then checkRangeFast_sound s3_vst_chk_405 (by omega) (by omega) else (if h : i < 33717 then checkRangeFast_sound s3_vst_chk_406 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_407 (by omega) (by omega))))
        else
          if h : i < 35767 then
            if h : i < 34711 then
              if h : i < 34231 then
                (if h : i < 33975 then (if h : i < 33915 then checkRangeFast_sound s3_vst_chk_408 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_409 (by omega) (by omega)) else (if h : i < 34066 then checkRangeFast_sound s3_vst_chk_410 (by omega) (by omega) else (if h : i < 34156 then checkRangeFast_sound s3_vst_chk_411 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_412 (by omega) (by omega))))
              else
                (if h : i < 34482 then (if h : i < 34280 then checkRangeFast_sound s3_vst_chk_413 (by omega) (by omega) else (if h : i < 34387 then checkRangeFast_sound s3_vst_chk_414 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_415 (by omega) (by omega))) else (if h : i < 34568 then checkRangeFast_sound s3_vst_chk_416 (by omega) (by omega) else (if h : i < 34656 then checkRangeFast_sound s3_vst_chk_417 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_418 (by omega) (by omega))))
            else
              if h : i < 35237 then
                (if h : i < 34857 then (if h : i < 34779 then checkRangeFast_sound s3_vst_chk_419 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_420 (by omega) (by omega)) else (if h : i < 35052 then checkRangeFast_sound s3_vst_chk_421 (by omega) (by omega) else (if h : i < 35178 then checkRangeFast_sound s3_vst_chk_422 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_423 (by omega) (by omega))))
              else
                (if h : i < 35501 then (if h : i < 35348 then checkRangeFast_sound s3_vst_chk_424 (by omega) (by omega) else (if h : i < 35429 then checkRangeFast_sound s3_vst_chk_425 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_426 (by omega) (by omega))) else (if h : i < 35612 then checkRangeFast_sound s3_vst_chk_427 (by omega) (by omega) else (if h : i < 35693 then checkRangeFast_sound s3_vst_chk_428 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_429 (by omega) (by omega))))
          else
            if h : i < 36901 then
              if h : i < 36231 then
                (if h : i < 35946 then (if h : i < 35865 then checkRangeFast_sound s3_vst_chk_430 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_431 (by omega) (by omega)) else (if h : i < 36066 then checkRangeFast_sound s3_vst_chk_432 (by omega) (by omega) else (if h : i < 36161 then checkRangeFast_sound s3_vst_chk_433 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_434 (by omega) (by omega))))
              else
                (if h : i < 36534 then (if h : i < 36335 then checkRangeFast_sound s3_vst_chk_435 (by omega) (by omega) else (if h : i < 36426 then checkRangeFast_sound s3_vst_chk_436 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_437 (by omega) (by omega))) else (if h : i < 36661 then checkRangeFast_sound s3_vst_chk_438 (by omega) (by omega) else (if h : i < 36765 then checkRangeFast_sound s3_vst_chk_439 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_440 (by omega) (by omega))))
            else
              if h : i < 37503 then
                (if h : i < 37257 then (if h : i < 37012 then checkRangeFast_sound s3_vst_chk_441 (by omega) (by omega) else (if h : i < 37135 then checkRangeFast_sound s3_vst_chk_442 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_443 (by omega) (by omega))) else (if h : i < 37349 then checkRangeFast_sound s3_vst_chk_444 (by omega) (by omega) else (if h : i < 37422 then checkRangeFast_sound s3_vst_chk_445 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_446 (by omega) (by omega))))
              else
                (if h : i < 37730 then (if h : i < 37572 then checkRangeFast_sound s3_vst_chk_447 (by omega) (by omega) else (if h : i < 37667 then checkRangeFast_sound s3_vst_chk_448 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_449 (by omega) (by omega))) else (if h : i < 37816 then checkRangeFast_sound s3_vst_chk_450 (by omega) (by omega) else (if h : i < 37893 then checkRangeFast_sound s3_vst_chk_451 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_452 (by omega) (by omega))))
      else
        if h : i < 43770 then
          if h : i < 40506 then
            if h : i < 39228 then
              if h : i < 38589 then
                (if h : i < 38147 then (if h : i < 38063 then checkRangeFast_sound s3_vst_chk_453 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_454 (by omega) (by omega)) else (if h : i < 38273 then checkRangeFast_sound s3_vst_chk_455 (by omega) (by omega) else (if h : i < 38479 then checkRangeFast_sound s3_vst_chk_456 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_457 (by omega) (by omega))))
              else
                (if h : i < 38873 then (if h : i < 38693 then checkRangeFast_sound s3_vst_chk_458 (by omega) (by omega) else (if h : i < 38762 then checkRangeFast_sound s3_vst_chk_459 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_460 (by omega) (by omega))) else (if h : i < 38992 then checkRangeFast_sound s3_vst_chk_461 (by omega) (by omega) else (if h : i < 39118 then checkRangeFast_sound s3_vst_chk_462 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_463 (by omega) (by omega))))
            else
              if h : i < 39852 then
                (if h : i < 39485 then (if h : i < 39349 then checkRangeFast_sound s3_vst_chk_464 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_465 (by omega) (by omega)) else (if h : i < 39615 then checkRangeFast_sound s3_vst_chk_466 (by omega) (by omega) else (if h : i < 39742 then checkRangeFast_sound s3_vst_chk_467 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_468 (by omega) (by omega))))
              else
                (if h : i < 40233 then (if h : i < 39989 then checkRangeFast_sound s3_vst_chk_469 (by omega) (by omega) else (if h : i < 40114 then checkRangeFast_sound s3_vst_chk_470 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_471 (by omega) (by omega))) else (if h : i < 40327 then checkRangeFast_sound s3_vst_chk_472 (by omega) (by omega) else (if h : i < 40419 then checkRangeFast_sound s3_vst_chk_473 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_474 (by omega) (by omega))))
          else
            if h : i < 42129 then
              if h : i < 41425 then
                (if h : i < 40781 then (if h : i < 40605 then checkRangeFast_sound s3_vst_chk_475 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_476 (by omega) (by omega)) else (if h : i < 41080 then checkRangeFast_sound s3_vst_chk_477 (by omega) (by omega) else (if h : i < 41254 then checkRangeFast_sound s3_vst_chk_478 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_479 (by omega) (by omega))))
              else
                (if h : i < 41774 then (if h : i < 41521 then checkRangeFast_sound s3_vst_chk_480 (by omega) (by omega) else (if h : i < 41654 then checkRangeFast_sound s3_vst_chk_481 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_482 (by omega) (by omega))) else (if h : i < 41856 then checkRangeFast_sound s3_vst_chk_483 (by omega) (by omega) else (if h : i < 41999 then checkRangeFast_sound s3_vst_chk_484 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_485 (by omega) (by omega))))
            else
              if h : i < 43121 then
                (if h : i < 42683 then (if h : i < 42246 then checkRangeFast_sound s3_vst_chk_486 (by omega) (by omega) else (if h : i < 42374 then checkRangeFast_sound s3_vst_chk_487 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_488 (by omega) (by omega))) else (if h : i < 42805 then checkRangeFast_sound s3_vst_chk_489 (by omega) (by omega) else (if h : i < 42958 then checkRangeFast_sound s3_vst_chk_490 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_491 (by omega) (by omega))))
              else
                (if h : i < 43504 then (if h : i < 43306 then checkRangeFast_sound s3_vst_chk_492 (by omega) (by omega) else (if h : i < 43412 then checkRangeFast_sound s3_vst_chk_493 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_494 (by omega) (by omega))) else (if h : i < 43579 then checkRangeFast_sound s3_vst_chk_495 (by omega) (by omega) else (if h : i < 43681 then checkRangeFast_sound s3_vst_chk_496 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_497 (by omega) (by omega))))
        else
          if h : i < 46053 then
            if h : i < 44892 then
              if h : i < 44216 then
                (if h : i < 43991 then (if h : i < 43856 then checkRangeFast_sound s3_vst_chk_498 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_499 (by omega) (by omega)) else (if h : i < 44069 then checkRangeFast_sound s3_vst_chk_500 (by omega) (by omega) else (if h : i < 44151 then checkRangeFast_sound s3_vst_chk_501 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_502 (by omega) (by omega))))
              else
                (if h : i < 44570 then (if h : i < 44385 then checkRangeFast_sound s3_vst_chk_503 (by omega) (by omega) else (if h : i < 44482 then checkRangeFast_sound s3_vst_chk_504 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_505 (by omega) (by omega))) else (if h : i < 44666 then checkRangeFast_sound s3_vst_chk_506 (by omega) (by omega) else (if h : i < 44784 then checkRangeFast_sound s3_vst_chk_507 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_508 (by omega) (by omega))))
            else
              if h : i < 45514 then
                (if h : i < 45240 then (if h : i < 44973 then checkRangeFast_sound s3_vst_chk_509 (by omega) (by omega) else (if h : i < 45124 then checkRangeFast_sound s3_vst_chk_510 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_511 (by omega) (by omega))) else (if h : i < 45354 then checkRangeFast_sound s3_vst_chk_512 (by omega) (by omega) else (if h : i < 45437 then checkRangeFast_sound s3_vst_chk_513 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_514 (by omega) (by omega))))
              else
                (if h : i < 45792 then (if h : i < 45611 then checkRangeFast_sound s3_vst_chk_515 (by omega) (by omega) else (if h : i < 45687 then checkRangeFast_sound s3_vst_chk_516 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_517 (by omega) (by omega))) else (if h : i < 45877 then checkRangeFast_sound s3_vst_chk_518 (by omega) (by omega) else (if h : i < 45961 then checkRangeFast_sound s3_vst_chk_519 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_520 (by omega) (by omega))))
          else
            if h : i < 47519 then
              if h : i < 46674 then
                (if h : i < 46323 then (if h : i < 46223 then checkRangeFast_sound s3_vst_chk_521 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_522 (by omega) (by omega)) else (if h : i < 46453 then checkRangeFast_sound s3_vst_chk_523 (by omega) (by omega) else (if h : i < 46550 then checkRangeFast_sound s3_vst_chk_524 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_525 (by omega) (by omega))))
              else
                (if h : i < 47088 then (if h : i < 46814 then checkRangeFast_sound s3_vst_chk_526 (by omega) (by omega) else (if h : i < 46930 then checkRangeFast_sound s3_vst_chk_527 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_528 (by omega) (by omega))) else (if h : i < 47222 then checkRangeFast_sound s3_vst_chk_529 (by omega) (by omega) else (if h : i < 47371 then checkRangeFast_sound s3_vst_chk_530 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_531 (by omega) (by omega))))
            else
              if h : i < 48366 then
                (if h : i < 47845 then (if h : i < 47641 then checkRangeFast_sound s3_vst_chk_532 (by omega) (by omega) else (if h : i < 47745 then checkRangeFast_sound s3_vst_chk_533 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_534 (by omega) (by omega))) else (if h : i < 48101 then checkRangeFast_sound s3_vst_chk_535 (by omega) (by omega) else (if h : i < 48237 then checkRangeFast_sound s3_vst_chk_536 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_537 (by omega) (by omega))))
              else
                (if h : i < 48836 then (if h : i < 48487 then checkRangeFast_sound s3_vst_chk_538 (by omega) (by omega) else (if h : i < 48721 then checkRangeFast_sound s3_vst_chk_539 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_540 (by omega) (by omega))) else (if h : i < 48936 then checkRangeFast_sound s3_vst_chk_541 (by omega) (by omega) else (if h : i < 49019 then checkRangeFast_sound s3_vst_chk_542 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_543 (by omega) (by omega))))
    else
      if h : i < 58690 then
        if h : i < 54126 then
          if h : i < 51355 then
            if h : i < 50224 then
              if h : i < 49612 then
                (if h : i < 49299 then (if h : i < 49214 then checkRangeFast_sound s3_vst_chk_544 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_545 (by omega) (by omega)) else (if h : i < 49391 then checkRangeFast_sound s3_vst_chk_546 (by omega) (by omega) else (if h : i < 49473 then checkRangeFast_sound s3_vst_chk_547 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_548 (by omega) (by omega))))
              else
                (if h : i < 49881 then (if h : i < 49693 then checkRangeFast_sound s3_vst_chk_549 (by omega) (by omega) else (if h : i < 49777 then checkRangeFast_sound s3_vst_chk_550 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_551 (by omega) (by omega))) else (if h : i < 49977 then checkRangeFast_sound s3_vst_chk_552 (by omega) (by omega) else (if h : i < 50101 then checkRangeFast_sound s3_vst_chk_553 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_554 (by omega) (by omega))))
            else
              if h : i < 50646 then
                (if h : i < 50385 then (if h : i < 50302 then checkRangeFast_sound s3_vst_chk_555 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_556 (by omega) (by omega)) else (if h : i < 50474 then checkRangeFast_sound s3_vst_chk_557 (by omega) (by omega) else (if h : i < 50558 then checkRangeFast_sound s3_vst_chk_558 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_559 (by omega) (by omega))))
              else
                (if h : i < 50985 then (if h : i < 50768 then checkRangeFast_sound s3_vst_chk_560 (by omega) (by omega) else (if h : i < 50861 then checkRangeFast_sound s3_vst_chk_561 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_562 (by omega) (by omega))) else (if h : i < 51093 then checkRangeFast_sound s3_vst_chk_563 (by omega) (by omega) else (if h : i < 51220 then checkRangeFast_sound s3_vst_chk_564 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_565 (by omega) (by omega))))
          else
            if h : i < 52854 then
              if h : i < 52058 then
                (if h : i < 51597 then (if h : i < 51475 then checkRangeFast_sound s3_vst_chk_566 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_567 (by omega) (by omega)) else (if h : i < 51735 then checkRangeFast_sound s3_vst_chk_568 (by omega) (by omega) else (if h : i < 51873 then checkRangeFast_sound s3_vst_chk_569 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_570 (by omega) (by omega))))
              else
                (if h : i < 52492 then (if h : i < 52162 then checkRangeFast_sound s3_vst_chk_571 (by omega) (by omega) else (if h : i < 52276 then checkRangeFast_sound s3_vst_chk_572 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_573 (by omega) (by omega))) else (if h : i < 52619 then checkRangeFast_sound s3_vst_chk_574 (by omega) (by omega) else (if h : i < 52747 then checkRangeFast_sound s3_vst_chk_575 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_576 (by omega) (by omega))))
            else
              if h : i < 53489 then
                (if h : i < 53188 then (if h : i < 52962 then checkRangeFast_sound s3_vst_chk_577 (by omega) (by omega) else (if h : i < 53094 then checkRangeFast_sound s3_vst_chk_578 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_579 (by omega) (by omega))) else (if h : i < 53273 then checkRangeFast_sound s3_vst_chk_580 (by omega) (by omega) else (if h : i < 53355 then checkRangeFast_sound s3_vst_chk_581 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_582 (by omega) (by omega))))
              else
                (if h : i < 53786 then (if h : i < 53587 then checkRangeFast_sound s3_vst_chk_583 (by omega) (by omega) else (if h : i < 53693 then checkRangeFast_sound s3_vst_chk_584 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_585 (by omega) (by omega))) else (if h : i < 53886 then checkRangeFast_sound s3_vst_chk_586 (by omega) (by omega) else (if h : i < 54024 then checkRangeFast_sound s3_vst_chk_587 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_588 (by omega) (by omega))))
        else
          if h : i < 56425 then
            if h : i < 55122 then
              if h : i < 54514 then
                (if h : i < 54282 then (if h : i < 54200 then checkRangeFast_sound s3_vst_chk_589 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_590 (by omega) (by omega)) else (if h : i < 54373 then checkRangeFast_sound s3_vst_chk_591 (by omega) (by omega) else (if h : i < 54434 then checkRangeFast_sound s3_vst_chk_592 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_593 (by omega) (by omega))))
              else
                (if h : i < 54854 then (if h : i < 54672 then checkRangeFast_sound s3_vst_chk_594 (by omega) (by omega) else (if h : i < 54761 then checkRangeFast_sound s3_vst_chk_595 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_596 (by omega) (by omega))) else (if h : i < 54936 then checkRangeFast_sound s3_vst_chk_597 (by omega) (by omega) else (if h : i < 55002 then checkRangeFast_sound s3_vst_chk_598 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_599 (by omega) (by omega))))
            else
              if h : i < 55753 then
                (if h : i < 55398 then (if h : i < 55193 then checkRangeFast_sound s3_vst_chk_600 (by omega) (by omega) else (if h : i < 55298 then checkRangeFast_sound s3_vst_chk_601 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_602 (by omega) (by omega))) else (if h : i < 55484 then checkRangeFast_sound s3_vst_chk_603 (by omega) (by omega) else (if h : i < 55619 then checkRangeFast_sound s3_vst_chk_604 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_605 (by omega) (by omega))))
              else
                (if h : i < 56047 then (if h : i < 55868 then checkRangeFast_sound s3_vst_chk_606 (by omega) (by omega) else (if h : i < 55970 then checkRangeFast_sound s3_vst_chk_607 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_608 (by omega) (by omega))) else (if h : i < 56205 then checkRangeFast_sound s3_vst_chk_609 (by omega) (by omega) else (if h : i < 56304 then checkRangeFast_sound s3_vst_chk_610 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_611 (by omega) (by omega))))
          else
            if h : i < 57376 then
              if h : i < 56862 then
                (if h : i < 56600 then (if h : i < 56520 then checkRangeFast_sound s3_vst_chk_612 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_613 (by omega) (by omega)) else (if h : i < 56680 then checkRangeFast_sound s3_vst_chk_614 (by omega) (by omega) else (if h : i < 56781 then checkRangeFast_sound s3_vst_chk_615 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_616 (by omega) (by omega))))
              else
                (if h : i < 57121 then (if h : i < 56921 then checkRangeFast_sound s3_vst_chk_617 (by omega) (by omega) else (if h : i < 56997 then checkRangeFast_sound s3_vst_chk_618 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_619 (by omega) (by omega))) else (if h : i < 57201 then checkRangeFast_sound s3_vst_chk_620 (by omega) (by omega) else (if h : i < 57283 then checkRangeFast_sound s3_vst_chk_621 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_622 (by omega) (by omega))))
            else
              if h : i < 58071 then
                (if h : i < 57732 then (if h : i < 57461 then checkRangeFast_sound s3_vst_chk_623 (by omega) (by omega) else (if h : i < 57555 then checkRangeFast_sound s3_vst_chk_624 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_625 (by omega) (by omega))) else (if h : i < 57842 then checkRangeFast_sound s3_vst_chk_626 (by omega) (by omega) else (if h : i < 57956 then checkRangeFast_sound s3_vst_chk_627 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_628 (by omega) (by omega))))
              else
                (if h : i < 58333 then (if h : i < 58135 then checkRangeFast_sound s3_vst_chk_629 (by omega) (by omega) else (if h : i < 58219 then checkRangeFast_sound s3_vst_chk_630 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_631 (by omega) (by omega))) else (if h : i < 58448 then checkRangeFast_sound s3_vst_chk_632 (by omega) (by omega) else (if h : i < 58555 then checkRangeFast_sound s3_vst_chk_633 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_634 (by omega) (by omega))))
      else
        if h : i < 64350 then
          if h : i < 61696 then
            if h : i < 60047 then
              if h : i < 59275 then
                (if h : i < 58916 then (if h : i < 58808 then checkRangeFast_sound s3_vst_chk_635 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_636 (by omega) (by omega)) else (if h : i < 59036 then checkRangeFast_sound s3_vst_chk_637 (by omega) (by omega) else (if h : i < 59162 then checkRangeFast_sound s3_vst_chk_638 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_639 (by omega) (by omega))))
              else
                (if h : i < 59638 then (if h : i < 59405 then checkRangeFast_sound s3_vst_chk_640 (by omega) (by omega) else (if h : i < 59524 then checkRangeFast_sound s3_vst_chk_641 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_642 (by omega) (by omega))) else (if h : i < 59780 then checkRangeFast_sound s3_vst_chk_643 (by omega) (by omega) else (if h : i < 59923 then checkRangeFast_sound s3_vst_chk_644 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_645 (by omega) (by omega))))
            else
              if h : i < 60981 then
                (if h : i < 60271 then (if h : i < 60149 then checkRangeFast_sound s3_vst_chk_646 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_647 (by omega) (by omega)) else (if h : i < 60612 then checkRangeFast_sound s3_vst_chk_648 (by omega) (by omega) else (if h : i < 60781 then checkRangeFast_sound s3_vst_chk_649 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_650 (by omega) (by omega))))
              else
                (if h : i < 61319 then (if h : i < 61089 then checkRangeFast_sound s3_vst_chk_651 (by omega) (by omega) else (if h : i < 61220 then checkRangeFast_sound s3_vst_chk_652 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_653 (by omega) (by omega))) else (if h : i < 61425 then checkRangeFast_sound s3_vst_chk_654 (by omega) (by omega) else (if h : i < 61574 then checkRangeFast_sound s3_vst_chk_655 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_656 (by omega) (by omega))))
          else
            if h : i < 63092 then
              if h : i < 62529 then
                (if h : i < 62106 then (if h : i < 61803 then checkRangeFast_sound s3_vst_chk_657 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_658 (by omega) (by omega)) else (if h : i < 62263 then checkRangeFast_sound s3_vst_chk_659 (by omega) (by omega) else (if h : i < 62412 then checkRangeFast_sound s3_vst_chk_660 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_661 (by omega) (by omega))))
              else
                (if h : i < 62798 then (if h : i < 62623 then checkRangeFast_sound s3_vst_chk_662 (by omega) (by omega) else (if h : i < 62701 then checkRangeFast_sound s3_vst_chk_663 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_664 (by omega) (by omega))) else (if h : i < 62909 then checkRangeFast_sound s3_vst_chk_665 (by omega) (by omega) else (if h : i < 63014 then checkRangeFast_sound s3_vst_chk_666 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_667 (by omega) (by omega))))
            else
              if h : i < 63691 then
                (if h : i < 63374 then (if h : i < 63215 then checkRangeFast_sound s3_vst_chk_668 (by omega) (by omega) else (if h : i < 63308 then checkRangeFast_sound s3_vst_chk_669 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_670 (by omega) (by omega))) else (if h : i < 63511 then checkRangeFast_sound s3_vst_chk_671 (by omega) (by omega) else (if h : i < 63603 then checkRangeFast_sound s3_vst_chk_672 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_673 (by omega) (by omega))))
              else
                (if h : i < 63996 then (if h : i < 63773 then checkRangeFast_sound s3_vst_chk_674 (by omega) (by omega) else (if h : i < 63904 then checkRangeFast_sound s3_vst_chk_675 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_676 (by omega) (by omega))) else (if h : i < 64114 then checkRangeFast_sound s3_vst_chk_677 (by omega) (by omega) else (if h : i < 64212 then checkRangeFast_sound s3_vst_chk_678 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_679 (by omega) (by omega))))
        else
          if h : i < 66973 then
            if h : i < 65452 then
              if h : i < 64822 then
                (if h : i < 64546 then (if h : i < 64461 then checkRangeFast_sound s3_vst_chk_680 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_681 (by omega) (by omega)) else (if h : i < 64648 then checkRangeFast_sound s3_vst_chk_682 (by omega) (by omega) else (if h : i < 64749 then checkRangeFast_sound s3_vst_chk_683 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_684 (by omega) (by omega))))
              else
                (if h : i < 65091 then (if h : i < 64916 then checkRangeFast_sound s3_vst_chk_685 (by omega) (by omega) else (if h : i < 65010 then checkRangeFast_sound s3_vst_chk_686 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_687 (by omega) (by omega))) else (if h : i < 65187 then checkRangeFast_sound s3_vst_chk_688 (by omega) (by omega) else (if h : i < 65289 then checkRangeFast_sound s3_vst_chk_689 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_690 (by omega) (by omega))))
            else
              if h : i < 66177 then
                (if h : i < 65791 then (if h : i < 65568 then checkRangeFast_sound s3_vst_chk_691 (by omega) (by omega) else (if h : i < 65667 then checkRangeFast_sound s3_vst_chk_692 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_693 (by omega) (by omega))) else (if h : i < 65934 then checkRangeFast_sound s3_vst_chk_694 (by omega) (by omega) else (if h : i < 66061 then checkRangeFast_sound s3_vst_chk_695 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_696 (by omega) (by omega))))
              else
                (if h : i < 66569 then (if h : i < 66302 then checkRangeFast_sound s3_vst_chk_697 (by omega) (by omega) else (if h : i < 66439 then checkRangeFast_sound s3_vst_chk_698 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_699 (by omega) (by omega))) else (if h : i < 66699 then checkRangeFast_sound s3_vst_chk_700 (by omega) (by omega) else (if h : i < 66825 then checkRangeFast_sound s3_vst_chk_701 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_702 (by omega) (by omega))))
          else
            if h : i < 68609 then
              if h : i < 67627 then
                (if h : i < 67261 then (if h : i < 67123 then checkRangeFast_sound s3_vst_chk_703 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_704 (by omega) (by omega)) else (if h : i < 67392 then checkRangeFast_sound s3_vst_chk_705 (by omega) (by omega) else (if h : i < 67526 then checkRangeFast_sound s3_vst_chk_706 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_707 (by omega) (by omega))))
              else
                (if h : i < 68233 then (if h : i < 67742 then checkRangeFast_sound s3_vst_chk_708 (by omega) (by omega) else (if h : i < 68060 then checkRangeFast_sound s3_vst_chk_709 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_710 (by omega) (by omega))) else (if h : i < 68381 then checkRangeFast_sound s3_vst_chk_711 (by omega) (by omega) else (if h : i < 68498 then checkRangeFast_sound s3_vst_chk_712 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_713 (by omega) (by omega))))
            else
              if h : i < 69586 then
                (if h : i < 68988 then (if h : i < 68747 then checkRangeFast_sound s3_vst_chk_714 (by omega) (by omega) else (if h : i < 68874 then checkRangeFast_sound s3_vst_chk_715 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_716 (by omega) (by omega))) else (if h : i < 69288 then checkRangeFast_sound s3_vst_chk_717 (by omega) (by omega) else (if h : i < 69414 then checkRangeFast_sound s3_vst_chk_718 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_719 (by omega) (by omega))))
              else
                (if h : i < 69969 then (if h : i < 69744 then checkRangeFast_sound s3_vst_chk_720 (by omega) (by omega) else (if h : i < 69866 then checkRangeFast_sound s3_vst_chk_721 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_722 (by omega) (by omega))) else (if h : i < 70064 then checkRangeFast_sound s3_vst_chk_723 (by omega) (by omega) else (if h : i < 70174 then checkRangeFast_sound s3_vst_chk_724 (by omega) (by omega) else checkRangeFast_sound s3_vst_chk_725 (by omega) (by omega))))

private theorem s3_pe_all : ∀ i < 27330, (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) i = true := fun i hi =>
  if h : i < 13666 then
    if h : i < 6819 then
      if h : i < 3482 then
        if h : i < 1958 then
          if h : i < 964 then
            if h : i < 536 then
              (if h : i < 230 then (if h : i < 123 then checkRangeFast_sound s3_pe_chk_0 (by omega) (by omega) else (if h : i < 180 then checkRangeFast_sound s3_pe_chk_1 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_2 (by omega) (by omega))) else (if h : i < 414 then (if h : i < 310 then checkRangeFast_sound s3_pe_chk_3 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_4 (by omega) (by omega)) else (if h : i < 478 then checkRangeFast_sound s3_pe_chk_5 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_6 (by omega) (by omega))))
            else
              (if h : i < 712 then (if h : i < 618 then (if h : i < 575 then checkRangeFast_sound s3_pe_chk_7 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_8 (by omega) (by omega)) else (if h : i < 664 then checkRangeFast_sound s3_pe_chk_9 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_10 (by omega) (by omega))) else (if h : i < 812 then (if h : i < 753 then checkRangeFast_sound s3_pe_chk_11 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_12 (by omega) (by omega)) else (if h : i < 866 then checkRangeFast_sound s3_pe_chk_13 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_14 (by omega) (by omega))))
          else
            if h : i < 1367 then
              (if h : i < 1199 then (if h : i < 1011 then checkRangeFast_sound s3_pe_chk_15 (by omega) (by omega) else (if h : i < 1076 then checkRangeFast_sound s3_pe_chk_16 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_17 (by omega) (by omega))) else (if h : i < 1273 then (if h : i < 1234 then checkRangeFast_sound s3_pe_chk_18 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_19 (by omega) (by omega)) else (if h : i < 1325 then checkRangeFast_sound s3_pe_chk_20 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_21 (by omega) (by omega))))
            else
              (if h : i < 1741 then (if h : i < 1500 then (if h : i < 1438 then checkRangeFast_sound s3_pe_chk_22 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_23 (by omega) (by omega)) else (if h : i < 1624 then checkRangeFast_sound s3_pe_chk_24 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_25 (by omega) (by omega))) else (if h : i < 1883 then (if h : i < 1846 then checkRangeFast_sound s3_pe_chk_26 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_27 (by omega) (by omega)) else (if h : i < 1915 then checkRangeFast_sound s3_pe_chk_28 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_29 (by omega) (by omega))))
        else
          if h : i < 2848 then
            if h : i < 2449 then
              (if h : i < 2215 then (if h : i < 2013 then checkRangeFast_sound s3_pe_chk_30 (by omega) (by omega) else (if h : i < 2130 then checkRangeFast_sound s3_pe_chk_31 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_32 (by omega) (by omega))) else (if h : i < 2343 then (if h : i < 2279 then checkRangeFast_sound s3_pe_chk_33 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_34 (by omega) (by omega)) else (if h : i < 2402 then checkRangeFast_sound s3_pe_chk_35 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_36 (by omega) (by omega))))
            else
              (if h : i < 2724 then (if h : i < 2571 then (if h : i < 2506 then checkRangeFast_sound s3_pe_chk_37 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_38 (by omega) (by omega)) else (if h : i < 2631 then checkRangeFast_sound s3_pe_chk_39 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_40 (by omega) (by omega))) else (if h : i < 2795 then (if h : i < 2756 then checkRangeFast_sound s3_pe_chk_41 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_42 (by omega) (by omega)) else (if h : i < 2823 then checkRangeFast_sound s3_pe_chk_43 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_44 (by omega) (by omega))))
          else
            if h : i < 3158 then
              (if h : i < 3003 then (if h : i < 2930 then (if h : i < 2894 then checkRangeFast_sound s3_pe_chk_45 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_46 (by omega) (by omega)) else (if h : i < 2957 then checkRangeFast_sound s3_pe_chk_47 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_48 (by omega) (by omega))) else (if h : i < 3074 then (if h : i < 3033 then checkRangeFast_sound s3_pe_chk_49 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_50 (by omega) (by omega)) else (if h : i < 3118 then checkRangeFast_sound s3_pe_chk_51 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_52 (by omega) (by omega))))
            else
              (if h : i < 3320 then (if h : i < 3259 then (if h : i < 3197 then checkRangeFast_sound s3_pe_chk_53 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_54 (by omega) (by omega)) else (if h : i < 3282 then checkRangeFast_sound s3_pe_chk_55 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_56 (by omega) (by omega))) else (if h : i < 3431 then (if h : i < 3351 then checkRangeFast_sound s3_pe_chk_57 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_58 (by omega) (by omega)) else (if h : i < 3456 then checkRangeFast_sound s3_pe_chk_59 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_60 (by omega) (by omega))))
      else
        if h : i < 5254 then
          if h : i < 4125 then
            if h : i < 3874 then
              (if h : i < 3603 then (if h : i < 3516 then checkRangeFast_sound s3_pe_chk_61 (by omega) (by omega) else (if h : i < 3554 then checkRangeFast_sound s3_pe_chk_62 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_63 (by omega) (by omega))) else (if h : i < 3787 then (if h : i < 3692 then checkRangeFast_sound s3_pe_chk_64 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_65 (by omega) (by omega)) else (if h : i < 3857 then checkRangeFast_sound s3_pe_chk_66 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_67 (by omega) (by omega))))
            else
              (if h : i < 4003 then (if h : i < 3925 then (if h : i < 3905 then checkRangeFast_sound s3_pe_chk_68 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_69 (by omega) (by omega)) else (if h : i < 3971 then checkRangeFast_sound s3_pe_chk_70 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_71 (by omega) (by omega))) else (if h : i < 4082 then (if h : i < 4044 then checkRangeFast_sound s3_pe_chk_72 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_73 (by omega) (by omega)) else (if h : i < 4100 then checkRangeFast_sound s3_pe_chk_74 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_75 (by omega) (by omega))))
          else
            if h : i < 4636 then
              (if h : i < 4306 then (if h : i < 4209 then checkRangeFast_sound s3_pe_chk_76 (by omega) (by omega) else (if h : i < 4252 then checkRangeFast_sound s3_pe_chk_77 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_78 (by omega) (by omega))) else (if h : i < 4411 then (if h : i < 4366 then checkRangeFast_sound s3_pe_chk_79 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_80 (by omega) (by omega)) else (if h : i < 4491 then checkRangeFast_sound s3_pe_chk_81 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_82 (by omega) (by omega))))
            else
              (if h : i < 4970 then (if h : i < 4813 then (if h : i < 4727 then checkRangeFast_sound s3_pe_chk_83 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_84 (by omega) (by omega)) else (if h : i < 4881 then checkRangeFast_sound s3_pe_chk_85 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_86 (by omega) (by omega))) else (if h : i < 5084 then (if h : i < 5036 then checkRangeFast_sound s3_pe_chk_87 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_88 (by omega) (by omega)) else (if h : i < 5169 then checkRangeFast_sound s3_pe_chk_89 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_90 (by omega) (by omega))))
        else
          if h : i < 5934 then
            if h : i < 5571 then
              (if h : i < 5460 then (if h : i < 5370 then checkRangeFast_sound s3_pe_chk_91 (by omega) (by omega) else (if h : i < 5447 then checkRangeFast_sound s3_pe_chk_92 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_93 (by omega) (by omega))) else (if h : i < 5512 then (if h : i < 5489 then checkRangeFast_sound s3_pe_chk_94 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_95 (by omega) (by omega)) else (if h : i < 5534 then checkRangeFast_sound s3_pe_chk_96 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_97 (by omega) (by omega))))
            else
              (if h : i < 5656 then (if h : i < 5604 then (if h : i < 5580 then checkRangeFast_sound s3_pe_chk_98 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_99 (by omega) (by omega)) else (if h : i < 5624 then checkRangeFast_sound s3_pe_chk_100 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_101 (by omega) (by omega))) else (if h : i < 5809 then (if h : i < 5750 then checkRangeFast_sound s3_pe_chk_102 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_103 (by omega) (by omega)) else (if h : i < 5881 then checkRangeFast_sound s3_pe_chk_104 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_105 (by omega) (by omega))))
          else
            if h : i < 6373 then
              (if h : i < 6214 then (if h : i < 6088 then (if h : i < 5993 then checkRangeFast_sound s3_pe_chk_106 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_107 (by omega) (by omega)) else (if h : i < 6162 then checkRangeFast_sound s3_pe_chk_108 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_109 (by omega) (by omega))) else (if h : i < 6285 then (if h : i < 6236 then checkRangeFast_sound s3_pe_chk_110 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_111 (by omega) (by omega)) else (if h : i < 6328 then checkRangeFast_sound s3_pe_chk_112 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_113 (by omega) (by omega))))
            else
              (if h : i < 6597 then (if h : i < 6461 then (if h : i < 6410 then checkRangeFast_sound s3_pe_chk_114 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_115 (by omega) (by omega)) else (if h : i < 6508 then checkRangeFast_sound s3_pe_chk_116 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_117 (by omega) (by omega))) else (if h : i < 6675 then (if h : i < 6636 then checkRangeFast_sound s3_pe_chk_118 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_119 (by omega) (by omega)) else (if h : i < 6721 then checkRangeFast_sound s3_pe_chk_120 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_121 (by omega) (by omega))))
    else
      if h : i < 10037 then
        if h : i < 8487 then
          if h : i < 7738 then
            if h : i < 7054 then
              (if h : i < 6910 then (if h : i < 6841 then checkRangeFast_sound s3_pe_chk_122 (by omega) (by omega) else (if h : i < 6875 then checkRangeFast_sound s3_pe_chk_123 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_124 (by omega) (by omega))) else (if h : i < 6989 then (if h : i < 6950 then checkRangeFast_sound s3_pe_chk_125 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_126 (by omega) (by omega)) else (if h : i < 7014 then checkRangeFast_sound s3_pe_chk_127 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_128 (by omega) (by omega))))
            else
              (if h : i < 7382 then (if h : i < 7163 then (if h : i < 7112 then checkRangeFast_sound s3_pe_chk_129 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_130 (by omega) (by omega)) else (if h : i < 7242 then checkRangeFast_sound s3_pe_chk_131 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_132 (by omega) (by omega))) else (if h : i < 7595 then (if h : i < 7488 then checkRangeFast_sound s3_pe_chk_133 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_134 (by omega) (by omega)) else (if h : i < 7669 then checkRangeFast_sound s3_pe_chk_135 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_136 (by omega) (by omega))))
          else
            if h : i < 8110 then
              (if h : i < 7993 then (if h : i < 7848 then checkRangeFast_sound s3_pe_chk_137 (by omega) (by omega) else (if h : i < 7965 then checkRangeFast_sound s3_pe_chk_138 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_139 (by omega) (by omega))) else (if h : i < 8046 then (if h : i < 8015 then checkRangeFast_sound s3_pe_chk_140 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_141 (by omega) (by omega)) else (if h : i < 8082 then checkRangeFast_sound s3_pe_chk_142 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_143 (by omega) (by omega))))
            else
              (if h : i < 8268 then (if h : i < 8191 then (if h : i < 8143 then checkRangeFast_sound s3_pe_chk_144 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_145 (by omega) (by omega)) else (if h : i < 8244 then checkRangeFast_sound s3_pe_chk_146 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_147 (by omega) (by omega))) else (if h : i < 8433 then (if h : i < 8340 then checkRangeFast_sound s3_pe_chk_148 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_149 (by omega) (by omega)) else (if h : i < 8465 then checkRangeFast_sound s3_pe_chk_150 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_151 (by omega) (by omega))))
        else
          if h : i < 9323 then
            if h : i < 8991 then
              (if h : i < 8733 then (if h : i < 8596 then checkRangeFast_sound s3_pe_chk_152 (by omega) (by omega) else (if h : i < 8670 then checkRangeFast_sound s3_pe_chk_153 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_154 (by omega) (by omega))) else (if h : i < 8853 then (if h : i < 8779 then checkRangeFast_sound s3_pe_chk_155 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_156 (by omega) (by omega)) else (if h : i < 8941 then checkRangeFast_sound s3_pe_chk_157 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_158 (by omega) (by omega))))
            else
              (if h : i < 9167 then (if h : i < 9084 then (if h : i < 9043 then checkRangeFast_sound s3_pe_chk_159 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_160 (by omega) (by omega)) else (if h : i < 9132 then checkRangeFast_sound s3_pe_chk_161 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_162 (by omega) (by omega))) else (if h : i < 9251 then (if h : i < 9212 then checkRangeFast_sound s3_pe_chk_163 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_164 (by omega) (by omega)) else (if h : i < 9286 then checkRangeFast_sound s3_pe_chk_165 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_166 (by omega) (by omega))))
          else
            if h : i < 9736 then
              (if h : i < 9520 then (if h : i < 9441 then (if h : i < 9371 then checkRangeFast_sound s3_pe_chk_167 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_168 (by omega) (by omega)) else (if h : i < 9476 then checkRangeFast_sound s3_pe_chk_169 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_170 (by omega) (by omega))) else (if h : i < 9684 then (if h : i < 9558 then checkRangeFast_sound s3_pe_chk_171 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_172 (by omega) (by omega)) else (if h : i < 9721 then checkRangeFast_sound s3_pe_chk_173 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_174 (by omega) (by omega))))
            else
              (if h : i < 9875 then (if h : i < 9809 then (if h : i < 9781 then checkRangeFast_sound s3_pe_chk_175 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_176 (by omega) (by omega)) else (if h : i < 9846 then checkRangeFast_sound s3_pe_chk_177 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_178 (by omega) (by omega))) else (if h : i < 9924 then (if h : i < 9906 then checkRangeFast_sound s3_pe_chk_179 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_180 (by omega) (by omega)) else (if h : i < 9952 then checkRangeFast_sound s3_pe_chk_181 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_182 (by omega) (by omega))))
      else
        if h : i < 11966 then
          if h : i < 11135 then
            if h : i < 10378 then
              (if h : i < 10172 then (if h : i < 10080 then checkRangeFast_sound s3_pe_chk_183 (by omega) (by omega) else (if h : i < 10138 then checkRangeFast_sound s3_pe_chk_184 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_185 (by omega) (by omega))) else (if h : i < 10274 then (if h : i < 10242 then checkRangeFast_sound s3_pe_chk_186 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_187 (by omega) (by omega)) else (if h : i < 10337 then checkRangeFast_sound s3_pe_chk_188 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_189 (by omega) (by omega))))
            else
              (if h : i < 10783 then (if h : i < 10581 then (if h : i < 10443 then checkRangeFast_sound s3_pe_chk_190 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_191 (by omega) (by omega)) else (if h : i < 10693 then checkRangeFast_sound s3_pe_chk_192 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_193 (by omega) (by omega))) else (if h : i < 10968 then (if h : i < 10871 then checkRangeFast_sound s3_pe_chk_194 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_195 (by omega) (by omega)) else (if h : i < 11024 then checkRangeFast_sound s3_pe_chk_196 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_197 (by omega) (by omega))))
          else
            if h : i < 11490 then
              (if h : i < 11384 then (if h : i < 11228 then (if h : i < 11187 then checkRangeFast_sound s3_pe_chk_198 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_199 (by omega) (by omega)) else (if h : i < 11296 then checkRangeFast_sound s3_pe_chk_200 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_201 (by omega) (by omega))) else (if h : i < 11439 then (if h : i < 11414 then checkRangeFast_sound s3_pe_chk_202 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_203 (by omega) (by omega)) else (if h : i < 11469 then checkRangeFast_sound s3_pe_chk_204 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_205 (by omega) (by omega))))
            else
              (if h : i < 11744 then (if h : i < 11538 then (if h : i < 11514 then checkRangeFast_sound s3_pe_chk_206 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_207 (by omega) (by omega)) else (if h : i < 11603 then checkRangeFast_sound s3_pe_chk_208 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_209 (by omega) (by omega))) else (if h : i < 11857 then (if h : i < 11793 then checkRangeFast_sound s3_pe_chk_210 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_211 (by omega) (by omega)) else (if h : i < 11917 then checkRangeFast_sound s3_pe_chk_212 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_213 (by omega) (by omega))))
        else
          if h : i < 12802 then
            if h : i < 12404 then
              (if h : i < 12234 then (if h : i < 12028 then checkRangeFast_sound s3_pe_chk_214 (by omega) (by omega) else (if h : i < 12108 then checkRangeFast_sound s3_pe_chk_215 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_216 (by omega) (by omega))) else (if h : i < 12324 then (if h : i < 12282 then checkRangeFast_sound s3_pe_chk_217 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_218 (by omega) (by omega)) else (if h : i < 12364 then checkRangeFast_sound s3_pe_chk_219 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_220 (by omega) (by omega))))
            else
              (if h : i < 12596 then (if h : i < 12498 then (if h : i < 12440 then checkRangeFast_sound s3_pe_chk_221 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_222 (by omega) (by omega)) else (if h : i < 12543 then checkRangeFast_sound s3_pe_chk_223 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_224 (by omega) (by omega))) else (if h : i < 12692 then (if h : i < 12639 then checkRangeFast_sound s3_pe_chk_225 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_226 (by omega) (by omega)) else (if h : i < 12761 then checkRangeFast_sound s3_pe_chk_227 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_228 (by omega) (by omega))))
          else
            if h : i < 13318 then
              (if h : i < 13037 then (if h : i < 12948 then (if h : i < 12899 then checkRangeFast_sound s3_pe_chk_229 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_230 (by omega) (by omega)) else (if h : i < 12992 then checkRangeFast_sound s3_pe_chk_231 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_232 (by omega) (by omega))) else (if h : i < 13194 then (if h : i < 13106 then checkRangeFast_sound s3_pe_chk_233 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_234 (by omega) (by omega)) else (if h : i < 13288 then checkRangeFast_sound s3_pe_chk_235 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_236 (by omega) (by omega))))
            else
              (if h : i < 13476 then (if h : i < 13398 then (if h : i < 13349 then checkRangeFast_sound s3_pe_chk_237 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_238 (by omega) (by omega)) else (if h : i < 13435 then checkRangeFast_sound s3_pe_chk_239 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_240 (by omega) (by omega))) else (if h : i < 13532 then (if h : i < 13510 then checkRangeFast_sound s3_pe_chk_241 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_242 (by omega) (by omega)) else (if h : i < 13610 then checkRangeFast_sound s3_pe_chk_243 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_244 (by omega) (by omega))))
  else
    if h : i < 21355 then
      if h : i < 17795 then
        if h : i < 15805 then
          if h : i < 14839 then
            if h : i < 14309 then
              (if h : i < 13857 then (if h : i < 13726 then checkRangeFast_sound s3_pe_chk_245 (by omega) (by omega) else (if h : i < 13801 then checkRangeFast_sound s3_pe_chk_246 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_247 (by omega) (by omega))) else (if h : i < 14121 then (if h : i < 14020 then checkRangeFast_sound s3_pe_chk_248 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_249 (by omega) (by omega)) else (if h : i < 14217 then checkRangeFast_sound s3_pe_chk_250 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_251 (by omega) (by omega))))
            else
              (if h : i < 14622 then (if h : i < 14457 then (if h : i < 14408 then checkRangeFast_sound s3_pe_chk_252 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_253 (by omega) (by omega)) else (if h : i < 14549 then checkRangeFast_sound s3_pe_chk_254 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_255 (by omega) (by omega))) else (if h : i < 14784 then (if h : i < 14746 then checkRangeFast_sound s3_pe_chk_256 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_257 (by omega) (by omega)) else (if h : i < 14814 then checkRangeFast_sound s3_pe_chk_258 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_259 (by omega) (by omega))))
          else
            if h : i < 15274 then
              (if h : i < 14936 then (if h : i < 14868 then checkRangeFast_sound s3_pe_chk_260 (by omega) (by omega) else (if h : i < 14908 then checkRangeFast_sound s3_pe_chk_261 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_262 (by omega) (by omega))) else (if h : i < 15024 then (if h : i < 14972 then checkRangeFast_sound s3_pe_chk_263 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_264 (by omega) (by omega)) else (if h : i < 15127 then checkRangeFast_sound s3_pe_chk_265 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_266 (by omega) (by omega))))
            else
              (if h : i < 15632 then (if h : i < 15448 then (if h : i < 15374 then checkRangeFast_sound s3_pe_chk_267 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_268 (by omega) (by omega)) else (if h : i < 15517 then checkRangeFast_sound s3_pe_chk_269 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_270 (by omega) (by omega))) else (if h : i < 15723 then (if h : i < 15671 then checkRangeFast_sound s3_pe_chk_271 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_272 (by omega) (by omega)) else (if h : i < 15762 then checkRangeFast_sound s3_pe_chk_273 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_274 (by omega) (by omega))))
        else
          if h : i < 16582 then
            if h : i < 16153 then
              (if h : i < 15933 then (if h : i < 15847 then checkRangeFast_sound s3_pe_chk_275 (by omega) (by omega) else (if h : i < 15890 then checkRangeFast_sound s3_pe_chk_276 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_277 (by omega) (by omega))) else (if h : i < 16041 then (if h : i < 16007 then checkRangeFast_sound s3_pe_chk_278 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_279 (by omega) (by omega)) else (if h : i < 16091 then checkRangeFast_sound s3_pe_chk_280 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_281 (by omega) (by omega))))
            else
              (if h : i < 16431 then (if h : i < 16351 then (if h : i < 16243 then checkRangeFast_sound s3_pe_chk_282 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_283 (by omega) (by omega)) else (if h : i < 16395 then checkRangeFast_sound s3_pe_chk_284 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_285 (by omega) (by omega))) else (if h : i < 16523 then (if h : i < 16478 then checkRangeFast_sound s3_pe_chk_286 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_287 (by omega) (by omega)) else (if h : i < 16558 then checkRangeFast_sound s3_pe_chk_288 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_289 (by omega) (by omega))))
          else
            if h : i < 17233 then
              (if h : i < 16848 then (if h : i < 16724 then (if h : i < 16672 then checkRangeFast_sound s3_pe_chk_290 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_291 (by omega) (by omega)) else (if h : i < 16786 then checkRangeFast_sound s3_pe_chk_292 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_293 (by omega) (by omega))) else (if h : i < 17057 then (if h : i < 16911 then checkRangeFast_sound s3_pe_chk_294 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_295 (by omega) (by omega)) else (if h : i < 17132 then checkRangeFast_sound s3_pe_chk_296 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_297 (by omega) (by omega))))
            else
              (if h : i < 17571 then (if h : i < 17394 then (if h : i < 17337 then checkRangeFast_sound s3_pe_chk_298 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_299 (by omega) (by omega)) else (if h : i < 17486 then checkRangeFast_sound s3_pe_chk_300 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_301 (by omega) (by omega))) else (if h : i < 17725 then (if h : i < 17656 then checkRangeFast_sound s3_pe_chk_302 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_303 (by omega) (by omega)) else (if h : i < 17759 then checkRangeFast_sound s3_pe_chk_304 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_305 (by omega) (by omega))))
      else
        if h : i < 19643 then
          if h : i < 18617 then
            if h : i < 18254 then
              (if h : i < 17968 then (if h : i < 17831 then checkRangeFast_sound s3_pe_chk_306 (by omega) (by omega) else (if h : i < 17868 then checkRangeFast_sound s3_pe_chk_307 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_308 (by omega) (by omega))) else (if h : i < 18108 then (if h : i < 18040 then checkRangeFast_sound s3_pe_chk_309 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_310 (by omega) (by omega)) else (if h : i < 18229 then checkRangeFast_sound s3_pe_chk_311 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_312 (by omega) (by omega))))
            else
              (if h : i < 18426 then (if h : i < 18345 then (if h : i < 18306 then checkRangeFast_sound s3_pe_chk_313 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_314 (by omega) (by omega)) else (if h : i < 18386 then checkRangeFast_sound s3_pe_chk_315 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_316 (by omega) (by omega))) else (if h : i < 18506 then (if h : i < 18468 then checkRangeFast_sound s3_pe_chk_317 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_318 (by omega) (by omega)) else (if h : i < 18575 then checkRangeFast_sound s3_pe_chk_319 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_320 (by omega) (by omega))))
          else
            if h : i < 18982 then
              (if h : i < 18819 then (if h : i < 18660 then checkRangeFast_sound s3_pe_chk_321 (by omega) (by omega) else (if h : i < 18777 then checkRangeFast_sound s3_pe_chk_322 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_323 (by omega) (by omega))) else (if h : i < 18912 then (if h : i < 18866 then checkRangeFast_sound s3_pe_chk_324 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_325 (by omega) (by omega)) else (if h : i < 18950 then checkRangeFast_sound s3_pe_chk_326 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_327 (by omega) (by omega))))
            else
              (if h : i < 19210 then (if h : i < 19100 then (if h : i < 19047 then checkRangeFast_sound s3_pe_chk_328 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_329 (by omega) (by omega)) else (if h : i < 19157 then checkRangeFast_sound s3_pe_chk_330 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_331 (by omega) (by omega))) else (if h : i < 19442 then (if h : i < 19346 then checkRangeFast_sound s3_pe_chk_332 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_333 (by omega) (by omega)) else (if h : i < 19527 then checkRangeFast_sound s3_pe_chk_334 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_335 (by omega) (by omega))))
        else
          if h : i < 20712 then
            if h : i < 20085 then
              (if h : i < 19865 then (if h : i < 19700 then checkRangeFast_sound s3_pe_chk_336 (by omega) (by omega) else (if h : i < 19751 then checkRangeFast_sound s3_pe_chk_337 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_338 (by omega) (by omega))) else (if h : i < 20012 then (if h : i < 19920 then checkRangeFast_sound s3_pe_chk_339 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_340 (by omega) (by omega)) else (if h : i < 20046 then checkRangeFast_sound s3_pe_chk_341 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_342 (by omega) (by omega))))
            else
              (if h : i < 20320 then (if h : i < 20159 then (if h : i < 20121 then checkRangeFast_sound s3_pe_chk_343 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_344 (by omega) (by omega)) else (if h : i < 20269 then checkRangeFast_sound s3_pe_chk_345 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_346 (by omega) (by omega))) else (if h : i < 20531 then (if h : i < 20418 then checkRangeFast_sound s3_pe_chk_347 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_348 (by omega) (by omega)) else (if h : i < 20591 then checkRangeFast_sound s3_pe_chk_349 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_350 (by omega) (by omega))))
          else
            if h : i < 21113 then
              (if h : i < 20893 then (if h : i < 20802 then (if h : i < 20754 then checkRangeFast_sound s3_pe_chk_351 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_352 (by omega) (by omega)) else (if h : i < 20855 then checkRangeFast_sound s3_pe_chk_353 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_354 (by omega) (by omega))) else (if h : i < 21027 then (if h : i < 20963 then checkRangeFast_sound s3_pe_chk_355 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_356 (by omega) (by omega)) else (if h : i < 21103 then checkRangeFast_sound s3_pe_chk_357 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_358 (by omega) (by omega))))
            else
              (if h : i < 21248 then (if h : i < 21186 then (if h : i < 21157 then checkRangeFast_sound s3_pe_chk_359 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_360 (by omega) (by omega)) else (if h : i < 21211 then checkRangeFast_sound s3_pe_chk_361 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_362 (by omega) (by omega))) else (if h : i < 21297 then (if h : i < 21269 then checkRangeFast_sound s3_pe_chk_363 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_364 (by omega) (by omega)) else (if h : i < 21323 then checkRangeFast_sound s3_pe_chk_365 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_366 (by omega) (by omega))))
    else
      if h : i < 23949 then
        if h : i < 22502 then
          if h : i < 21977 then
            if h : i < 21607 then
              (if h : i < 21469 then (if h : i < 21389 then checkRangeFast_sound s3_pe_chk_367 (by omega) (by omega) else (if h : i < 21438 then checkRangeFast_sound s3_pe_chk_368 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_369 (by omega) (by omega))) else (if h : i < 21550 then (if h : i < 21525 then checkRangeFast_sound s3_pe_chk_370 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_371 (by omega) (by omega)) else (if h : i < 21577 then checkRangeFast_sound s3_pe_chk_372 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_373 (by omega) (by omega))))
            else
              (if h : i < 21892 then (if h : i < 21742 then (if h : i < 21647 then checkRangeFast_sound s3_pe_chk_374 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_375 (by omega) (by omega)) else (if h : i < 21858 then checkRangeFast_sound s3_pe_chk_376 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_377 (by omega) (by omega))) else (if h : i < 21937 then (if h : i < 21912 then checkRangeFast_sound s3_pe_chk_378 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_379 (by omega) (by omega)) else (if h : i < 21946 then checkRangeFast_sound s3_pe_chk_380 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_381 (by omega) (by omega))))
          else
            if h : i < 22133 then
              (if h : i < 22053 then (if h : i < 21999 then checkRangeFast_sound s3_pe_chk_382 (by omega) (by omega) else (if h : i < 22021 then checkRangeFast_sound s3_pe_chk_383 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_384 (by omega) (by omega))) else (if h : i < 22107 then (if h : i < 22079 then checkRangeFast_sound s3_pe_chk_385 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_386 (by omega) (by omega)) else (if h : i < 22117 then checkRangeFast_sound s3_pe_chk_387 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_388 (by omega) (by omega))))
            else
              (if h : i < 22326 then (if h : i < 22234 then (if h : i < 22167 then checkRangeFast_sound s3_pe_chk_389 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_390 (by omega) (by omega)) else (if h : i < 22272 then checkRangeFast_sound s3_pe_chk_391 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_392 (by omega) (by omega))) else (if h : i < 22405 then (if h : i < 22355 then checkRangeFast_sound s3_pe_chk_393 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_394 (by omega) (by omega)) else (if h : i < 22467 then checkRangeFast_sound s3_pe_chk_395 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_396 (by omega) (by omega))))
        else
          if h : i < 23434 then
            if h : i < 22992 then
              (if h : i < 22757 then (if h : i < 22551 then checkRangeFast_sound s3_pe_chk_397 (by omega) (by omega) else (if h : i < 22646 then checkRangeFast_sound s3_pe_chk_398 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_399 (by omega) (by omega))) else (if h : i < 22867 then (if h : i < 22807 then checkRangeFast_sound s3_pe_chk_400 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_401 (by omega) (by omega)) else (if h : i < 22919 then checkRangeFast_sound s3_pe_chk_402 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_403 (by omega) (by omega))))
            else
              (if h : i < 23199 then (if h : i < 23124 then (if h : i < 23052 then checkRangeFast_sound s3_pe_chk_404 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_405 (by omega) (by omega)) else (if h : i < 23164 then checkRangeFast_sound s3_pe_chk_406 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_407 (by omega) (by omega))) else (if h : i < 23324 then (if h : i < 23257 then checkRangeFast_sound s3_pe_chk_408 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_409 (by omega) (by omega)) else (if h : i < 23365 then checkRangeFast_sound s3_pe_chk_410 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_411 (by omega) (by omega))))
          else
            if h : i < 23634 then
              (if h : i < 23568 then (if h : i < 23535 then (if h : i < 23528 then checkRangeFast_sound s3_pe_chk_412 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_413 (by omega) (by omega)) else (if h : i < 23554 then checkRangeFast_sound s3_pe_chk_414 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_415 (by omega) (by omega))) else (if h : i < 23598 then (if h : i < 23584 then checkRangeFast_sound s3_pe_chk_416 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_417 (by omega) (by omega)) else (if h : i < 23616 then checkRangeFast_sound s3_pe_chk_418 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_419 (by omega) (by omega))))
            else
              (if h : i < 23697 then (if h : i < 23655 then (if h : i < 23641 then checkRangeFast_sound s3_pe_chk_420 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_421 (by omega) (by omega)) else (if h : i < 23673 then checkRangeFast_sound s3_pe_chk_422 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_423 (by omega) (by omega))) else (if h : i < 23755 then (if h : i < 23725 then checkRangeFast_sound s3_pe_chk_424 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_425 (by omega) (by omega)) else (if h : i < 23879 then checkRangeFast_sound s3_pe_chk_426 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_427 (by omega) (by omega))))
      else
        if h : i < 25480 then
          if h : i < 24724 then
            if h : i < 24372 then
              (if h : i < 24151 then (if h : i < 24018 then checkRangeFast_sound s3_pe_chk_428 (by omega) (by omega) else (if h : i < 24062 then checkRangeFast_sound s3_pe_chk_429 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_430 (by omega) (by omega))) else (if h : i < 24283 then (if h : i < 24260 then checkRangeFast_sound s3_pe_chk_431 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_432 (by omega) (by omega)) else (if h : i < 24328 then checkRangeFast_sound s3_pe_chk_433 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_434 (by omega) (by omega))))
            else
              (if h : i < 24539 then (if h : i < 24466 then (if h : i < 24423 then checkRangeFast_sound s3_pe_chk_435 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_436 (by omega) (by omega)) else (if h : i < 24503 then checkRangeFast_sound s3_pe_chk_437 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_438 (by omega) (by omega))) else (if h : i < 24625 then (if h : i < 24577 then checkRangeFast_sound s3_pe_chk_439 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_440 (by omega) (by omega)) else (if h : i < 24679 then checkRangeFast_sound s3_pe_chk_441 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_442 (by omega) (by omega))))
          else
            if h : i < 25161 then
              (if h : i < 25004 then (if h : i < 24796 then (if h : i < 24755 then checkRangeFast_sound s3_pe_chk_443 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_444 (by omega) (by omega)) else (if h : i < 24881 then checkRangeFast_sound s3_pe_chk_445 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_446 (by omega) (by omega))) else (if h : i < 25092 then (if h : i < 25060 then checkRangeFast_sound s3_pe_chk_447 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_448 (by omega) (by omega)) else (if h : i < 25124 then checkRangeFast_sound s3_pe_chk_449 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_450 (by omega) (by omega))))
            else
              (if h : i < 25279 then (if h : i < 25228 then (if h : i < 25189 then checkRangeFast_sound s3_pe_chk_451 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_452 (by omega) (by omega)) else (if h : i < 25256 then checkRangeFast_sound s3_pe_chk_453 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_454 (by omega) (by omega))) else (if h : i < 25383 then (if h : i < 25301 then checkRangeFast_sound s3_pe_chk_455 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_456 (by omega) (by omega)) else (if h : i < 25427 then checkRangeFast_sound s3_pe_chk_457 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_458 (by omega) (by omega))))
        else
          if h : i < 26636 then
            if h : i < 26011 then
              (if h : i < 25639 then (if h : i < 25539 then checkRangeFast_sound s3_pe_chk_459 (by omega) (by omega) else (if h : i < 25592 then checkRangeFast_sound s3_pe_chk_460 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_461 (by omega) (by omega))) else (if h : i < 25828 then (if h : i < 25704 then checkRangeFast_sound s3_pe_chk_462 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_463 (by omega) (by omega)) else (if h : i < 25925 then checkRangeFast_sound s3_pe_chk_464 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_465 (by omega) (by omega))))
            else
              (if h : i < 26333 then (if h : i < 26205 then (if h : i < 26105 then checkRangeFast_sound s3_pe_chk_466 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_467 (by omega) (by omega)) else (if h : i < 26254 then checkRangeFast_sound s3_pe_chk_468 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_469 (by omega) (by omega))) else (if h : i < 26468 then (if h : i < 26426 then checkRangeFast_sound s3_pe_chk_470 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_471 (by omega) (by omega)) else (if h : i < 26561 then checkRangeFast_sound s3_pe_chk_472 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_473 (by omega) (by omega))))
          else
            if h : i < 26821 then
              (if h : i < 26731 then (if h : i < 26679 then (if h : i < 26652 then checkRangeFast_sound s3_pe_chk_474 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_475 (by omega) (by omega)) else (if h : i < 26704 then checkRangeFast_sound s3_pe_chk_476 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_477 (by omega) (by omega))) else (if h : i < 26775 then (if h : i < 26757 then checkRangeFast_sound s3_pe_chk_478 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_479 (by omega) (by omega)) else (if h : i < 26800 then checkRangeFast_sound s3_pe_chk_480 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_481 (by omega) (by omega))))
            else
              (if h : i < 27065 then (if h : i < 26983 then (if h : i < 26890 then checkRangeFast_sound s3_pe_chk_482 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_483 (by omega) (by omega)) else (if h : i < 27019 then checkRangeFast_sound s3_pe_chk_484 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_485 (by omega) (by omega))) else (if h : i < 27219 then (if h : i < 27134 then checkRangeFast_sound s3_pe_chk_486 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_487 (by omega) (by omega)) else (if h : i < 27306 then checkRangeFast_sound s3_pe_chk_488 (by omega) (by omega) else checkRangeFast_sound s3_pe_chk_489 (by omega) (by omega))))

private theorem s3_node_all : ∀ i < 87444, (s3_checkNodeAll) i = true := fun i hi =>
  if h : i < 43764 then
    if h : i < 21785 then
      if h : i < 10758 then
        if h : i < 5165 then
          if h : i < 2302 then
            (if h : i < 1202 then (if h : i < 396 then checkRangeFast_sound s3_node_chk_0 (by omega) (by omega) else (if h : i < 807 then checkRangeFast_sound s3_node_chk_1 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_2 (by omega) (by omega))) else (if h : i < 1600 then checkRangeFast_sound s3_node_chk_3 (by omega) (by omega) else (if h : i < 1965 then checkRangeFast_sound s3_node_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_5 (by omega) (by omega))))
          else
            (if h : i < 3484 then (if h : i < 2675 then checkRangeFast_sound s3_node_chk_6 (by omega) (by omega) else (if h : i < 3058 then checkRangeFast_sound s3_node_chk_7 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_8 (by omega) (by omega))) else (if h : i < 4338 then (if h : i < 3909 then checkRangeFast_sound s3_node_chk_9 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_10 (by omega) (by omega)) else (if h : i < 4768 then checkRangeFast_sound s3_node_chk_11 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_12 (by omega) (by omega))))
        else
          if h : i < 7851 then
            (if h : i < 6374 then (if h : i < 5586 then checkRangeFast_sound s3_node_chk_13 (by omega) (by omega) else (if h : i < 5978 then checkRangeFast_sound s3_node_chk_14 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_15 (by omega) (by omega))) else (if h : i < 7095 then (if h : i < 6750 then checkRangeFast_sound s3_node_chk_16 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_17 (by omega) (by omega)) else (if h : i < 7452 then checkRangeFast_sound s3_node_chk_18 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_19 (by omega) (by omega))))
          else
            (if h : i < 9109 then (if h : i < 8250 then checkRangeFast_sound s3_node_chk_20 (by omega) (by omega) else (if h : i < 8679 then checkRangeFast_sound s3_node_chk_21 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_22 (by omega) (by omega))) else (if h : i < 9940 then (if h : i < 9539 then checkRangeFast_sound s3_node_chk_23 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_24 (by omega) (by omega)) else (if h : i < 10364 then checkRangeFast_sound s3_node_chk_25 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_26 (by omega) (by omega))))
      else
        if h : i < 16326 then
          if h : i < 13451 then
            (if h : i < 11886 then (if h : i < 11152 then checkRangeFast_sound s3_node_chk_27 (by omega) (by omega) else (if h : i < 11542 then checkRangeFast_sound s3_node_chk_28 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_29 (by omega) (by omega))) else (if h : i < 12630 then (if h : i < 12203 then checkRangeFast_sound s3_node_chk_30 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_31 (by omega) (by omega)) else (if h : i < 13016 then checkRangeFast_sound s3_node_chk_32 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_33 (by omega) (by omega))))
          else
            (if h : i < 14719 then (if h : i < 13877 then checkRangeFast_sound s3_node_chk_34 (by omega) (by omega) else (if h : i < 14303 then checkRangeFast_sound s3_node_chk_35 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_36 (by omega) (by omega))) else (if h : i < 15529 then (if h : i < 15129 then checkRangeFast_sound s3_node_chk_37 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_38 (by omega) (by omega)) else (if h : i < 15923 then checkRangeFast_sound s3_node_chk_39 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_40 (by omega) (by omega))))
        else
          if h : i < 19075 then
            (if h : i < 17396 then (if h : i < 16663 then checkRangeFast_sound s3_node_chk_41 (by omega) (by omega) else (if h : i < 16992 then checkRangeFast_sound s3_node_chk_42 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_43 (by omega) (by omega))) else (if h : i < 18218 then (if h : i < 17787 then checkRangeFast_sound s3_node_chk_44 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_45 (by omega) (by omega)) else (if h : i < 18645 then checkRangeFast_sound s3_node_chk_46 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_47 (by omega) (by omega))))
          else
            (if h : i < 20304 then (if h : i < 19498 then checkRangeFast_sound s3_node_chk_48 (by omega) (by omega) else (if h : i < 19899 then checkRangeFast_sound s3_node_chk_49 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_50 (by omega) (by omega))) else (if h : i < 21099 then (if h : i < 20701 then checkRangeFast_sound s3_node_chk_51 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_52 (by omega) (by omega)) else (if h : i < 21452 then checkRangeFast_sound s3_node_chk_53 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_54 (by omega) (by omega))))
    else
      if h : i < 32516 then
        if h : i < 26948 then
          if h : i < 24273 then
            (if h : i < 22983 then (if h : i < 22163 then checkRangeFast_sound s3_node_chk_55 (by omega) (by omega) else (if h : i < 22557 then checkRangeFast_sound s3_node_chk_56 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_57 (by omega) (by omega))) else (if h : i < 23415 then checkRangeFast_sound s3_node_chk_58 (by omega) (by omega) else (if h : i < 23843 then checkRangeFast_sound s3_node_chk_59 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_60 (by omega) (by omega))))
          else
            (if h : i < 25472 then (if h : i < 24670 then checkRangeFast_sound s3_node_chk_61 (by omega) (by omega) else (if h : i < 25082 then checkRangeFast_sound s3_node_chk_62 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_63 (by omega) (by omega))) else (if h : i < 26241 then (if h : i < 25873 then checkRangeFast_sound s3_node_chk_64 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_65 (by omega) (by omega)) else (if h : i < 26580 then checkRangeFast_sound s3_node_chk_66 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_67 (by omega) (by omega))))
        else
          if h : i < 29856 then
            (if h : i < 28179 then (if h : i < 27330 then checkRangeFast_sound s3_node_chk_68 (by omega) (by omega) else (if h : i < 27754 then checkRangeFast_sound s3_node_chk_69 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_70 (by omega) (by omega))) else (if h : i < 29038 then (if h : i < 28609 then checkRangeFast_sound s3_node_chk_71 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_72 (by omega) (by omega)) else (if h : i < 29436 then checkRangeFast_sound s3_node_chk_73 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_74 (by omega) (by omega))))
          else
            (if h : i < 31025 then (if h : i < 30246 then checkRangeFast_sound s3_node_chk_75 (by omega) (by omega) else (if h : i < 30646 then checkRangeFast_sound s3_node_chk_76 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_77 (by omega) (by omega))) else (if h : i < 31721 then (if h : i < 31368 then checkRangeFast_sound s3_node_chk_78 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_79 (by omega) (by omega)) else (if h : i < 32125 then checkRangeFast_sound s3_node_chk_80 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_81 (by omega) (by omega))))
      else
        if h : i < 38144 then
          if h : i < 35421 then
            (if h : i < 33805 then (if h : i < 32949 then checkRangeFast_sound s3_node_chk_82 (by omega) (by omega) else (if h : i < 33377 then checkRangeFast_sound s3_node_chk_83 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_84 (by omega) (by omega))) else (if h : i < 34631 then (if h : i < 34209 then checkRangeFast_sound s3_node_chk_85 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_86 (by omega) (by omega)) else (if h : i < 35026 then checkRangeFast_sound s3_node_chk_87 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_88 (by omega) (by omega))))
          else
            (if h : i < 36472 then (if h : i < 35817 then checkRangeFast_sound s3_node_chk_89 (by omega) (by omega) else (if h : i < 36154 then checkRangeFast_sound s3_node_chk_90 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_91 (by omega) (by omega))) else (if h : i < 37286 then (if h : i < 36899 then checkRangeFast_sound s3_node_chk_92 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_93 (by omega) (by omega)) else (if h : i < 37719 then checkRangeFast_sound s3_node_chk_94 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_95 (by omega) (by omega))))
        else
          if h : i < 40937 then
            (if h : i < 39398 then (if h : i < 38572 then checkRangeFast_sound s3_node_chk_96 (by omega) (by omega) else (if h : i < 38988 then checkRangeFast_sound s3_node_chk_97 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_98 (by omega) (by omega))) else (if h : i < 40193 then (if h : i < 39796 then checkRangeFast_sound s3_node_chk_99 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_100 (by omega) (by omega)) else (if h : i < 40592 then checkRangeFast_sound s3_node_chk_101 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_102 (by omega) (by omega))))
          else
            (if h : i < 42051 then (if h : i < 41266 then checkRangeFast_sound s3_node_chk_103 (by omega) (by omega) else (if h : i < 41663 then checkRangeFast_sound s3_node_chk_104 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_105 (by omega) (by omega))) else (if h : i < 42909 then (if h : i < 42476 then checkRangeFast_sound s3_node_chk_106 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_107 (by omega) (by omega)) else (if h : i < 43338 then checkRangeFast_sound s3_node_chk_108 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_109 (by omega) (by omega))))
  else
    if h : i < 65520 then
      if h : i < 54505 then
        if h : i < 48924 then
          if h : i < 46055 then
            (if h : i < 44963 then (if h : i < 44162 then checkRangeFast_sound s3_node_chk_110 (by omega) (by omega) else (if h : i < 44571 then checkRangeFast_sound s3_node_chk_111 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_112 (by omega) (by omega))) else (if h : i < 45363 then checkRangeFast_sound s3_node_chk_113 (by omega) (by omega) else (if h : i < 45719 then checkRangeFast_sound s3_node_chk_114 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_115 (by omega) (by omega))))
          else
            (if h : i < 47246 then (if h : i < 46432 then checkRangeFast_sound s3_node_chk_116 (by omega) (by omega) else (if h : i < 46821 then checkRangeFast_sound s3_node_chk_117 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_118 (by omega) (by omega))) else (if h : i < 48103 then (if h : i < 47672 then checkRangeFast_sound s3_node_chk_119 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_120 (by omega) (by omega)) else (if h : i < 48532 then checkRangeFast_sound s3_node_chk_121 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_122 (by omega) (by omega))))
        else
          if h : i < 51595 then
            (if h : i < 50132 then (if h : i < 49342 then checkRangeFast_sound s3_node_chk_123 (by omega) (by omega) else (if h : i < 49736 then checkRangeFast_sound s3_node_chk_124 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_125 (by omega) (by omega))) else (if h : i < 50839 then (if h : i < 50505 then checkRangeFast_sound s3_node_chk_126 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_127 (by omega) (by omega)) else (if h : i < 51203 then checkRangeFast_sound s3_node_chk_128 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_129 (by omega) (by omega))))
          else
            (if h : i < 52864 then (if h : i < 52003 then checkRangeFast_sound s3_node_chk_130 (by omega) (by omega) else (if h : i < 52436 then checkRangeFast_sound s3_node_chk_131 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_132 (by omega) (by omega))) else (if h : i < 53694 then (if h : i < 53293 then checkRangeFast_sound s3_node_chk_133 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_134 (by omega) (by omega)) else (if h : i < 54119 then checkRangeFast_sound s3_node_chk_135 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_136 (by omega) (by omega))))
      else
        if h : i < 60072 then
          if h : i < 57203 then
            (if h : i < 55634 then (if h : i < 54906 then checkRangeFast_sound s3_node_chk_137 (by omega) (by omega) else (if h : i < 55289 then checkRangeFast_sound s3_node_chk_138 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_139 (by omega) (by omega))) else (if h : i < 56378 then (if h : i < 55965 then checkRangeFast_sound s3_node_chk_140 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_141 (by omega) (by omega)) else (if h : i < 56769 then checkRangeFast_sound s3_node_chk_142 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_143 (by omega) (by omega))))
          else
            (if h : i < 58462 then (if h : i < 57630 then checkRangeFast_sound s3_node_chk_144 (by omega) (by omega) else (if h : i < 58055 then checkRangeFast_sound s3_node_chk_145 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_146 (by omega) (by omega))) else (if h : i < 59271 then (if h : i < 58883 then checkRangeFast_sound s3_node_chk_147 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_148 (by omega) (by omega)) else (if h : i < 59670 then checkRangeFast_sound s3_node_chk_149 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_150 (by omega) (by omega))))
        else
          if h : i < 62817 then
            (if h : i < 61138 then (if h : i < 60404 then checkRangeFast_sound s3_node_chk_151 (by omega) (by omega) else (if h : i < 60733 then checkRangeFast_sound s3_node_chk_152 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_153 (by omega) (by omega))) else (if h : i < 61961 then (if h : i < 61532 then checkRangeFast_sound s3_node_chk_154 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_155 (by omega) (by omega)) else (if h : i < 62389 then checkRangeFast_sound s3_node_chk_156 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_157 (by omega) (by omega))))
          else
            (if h : i < 64046 then (if h : i < 63236 then checkRangeFast_sound s3_node_chk_158 (by omega) (by omega) else (if h : i < 63640 then checkRangeFast_sound s3_node_chk_159 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_160 (by omega) (by omega))) else (if h : i < 64840 then (if h : i < 64437 then checkRangeFast_sound s3_node_chk_161 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_162 (by omega) (by omega)) else (if h : i < 65185 then checkRangeFast_sound s3_node_chk_163 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_164 (by omega) (by omega))))
    else
      if h : i < 76235 then
        if h : i < 70676 then
          if h : i < 68004 then
            (if h : i < 66718 then (if h : i < 65904 then checkRangeFast_sound s3_node_chk_165 (by omega) (by omega) else (if h : i < 66292 then checkRangeFast_sound s3_node_chk_166 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_167 (by omega) (by omega))) else (if h : i < 67149 then checkRangeFast_sound s3_node_chk_168 (by omega) (by omega) else (if h : i < 67575 then checkRangeFast_sound s3_node_chk_169 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_170 (by omega) (by omega))))
          else
            (if h : i < 69204 then (if h : i < 68400 then checkRangeFast_sound s3_node_chk_171 (by omega) (by omega) else (if h : i < 68811 then checkRangeFast_sound s3_node_chk_172 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_173 (by omega) (by omega))) else (if h : i < 69969 then (if h : i < 69602 then checkRangeFast_sound s3_node_chk_174 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_175 (by omega) (by omega)) else (if h : i < 70307 then checkRangeFast_sound s3_node_chk_176 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_177 (by omega) (by omega))))
        else
          if h : i < 73580 then
            (if h : i < 71906 then (if h : i < 71058 then checkRangeFast_sound s3_node_chk_178 (by omega) (by omega) else (if h : i < 71481 then checkRangeFast_sound s3_node_chk_179 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_180 (by omega) (by omega))) else (if h : i < 72763 then (if h : i < 72333 then checkRangeFast_sound s3_node_chk_181 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_182 (by omega) (by omega)) else (if h : i < 73160 then checkRangeFast_sound s3_node_chk_183 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_184 (by omega) (by omega))))
          else
            (if h : i < 74747 then (if h : i < 73969 then checkRangeFast_sound s3_node_chk_185 (by omega) (by omega) else (if h : i < 74368 then checkRangeFast_sound s3_node_chk_186 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_187 (by omega) (by omega))) else (if h : i < 75440 then (if h : i < 75089 then checkRangeFast_sound s3_node_chk_188 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_189 (by omega) (by omega)) else (if h : i < 75843 then checkRangeFast_sound s3_node_chk_190 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_191 (by omega) (by omega))))
      else
        if h : i < 81847 then
          if h : i < 79132 then
            (if h : i < 77521 then (if h : i < 76667 then checkRangeFast_sound s3_node_chk_192 (by omega) (by omega) else (if h : i < 77094 then checkRangeFast_sound s3_node_chk_193 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_194 (by omega) (by omega))) else (if h : i < 78345 then (if h : i < 77924 then checkRangeFast_sound s3_node_chk_195 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_196 (by omega) (by omega)) else (if h : i < 78739 then checkRangeFast_sound s3_node_chk_197 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_198 (by omega) (by omega))))
          else
            (if h : i < 80183 then (if h : i < 79529 then checkRangeFast_sound s3_node_chk_199 (by omega) (by omega) else (if h : i < 79863 then checkRangeFast_sound s3_node_chk_200 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_201 (by omega) (by omega))) else (if h : i < 80989 then (if h : i < 80605 then checkRangeFast_sound s3_node_chk_202 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_203 (by omega) (by omega)) else (if h : i < 81420 then checkRangeFast_sound s3_node_chk_204 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_205 (by omega) (by omega))))
        else
          if h : i < 84631 then
            (if h : i < 83094 then (if h : i < 82273 then checkRangeFast_sound s3_node_chk_206 (by omega) (by omega) else (if h : i < 82690 then checkRangeFast_sound s3_node_chk_207 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_208 (by omega) (by omega))) else (if h : i < 83890 then (if h : i < 83500 then checkRangeFast_sound s3_node_chk_209 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_210 (by omega) (by omega)) else (if h : i < 84292 then checkRangeFast_sound s3_node_chk_211 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_212 (by omega) (by omega))))
          else
            (if h : i < 85739 then (if h : i < 84966 then checkRangeFast_sound s3_node_chk_213 (by omega) (by omega) else (if h : i < 85353 then checkRangeFast_sound s3_node_chk_214 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_215 (by omega) (by omega))) else (if h : i < 86593 then (if h : i < 86162 then checkRangeFast_sound s3_node_chk_216 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_217 (by omega) (by omega)) else (if h : i < 87017 then checkRangeFast_sound s3_node_chk_218 (by omega) (by omega) else checkRangeFast_sound s3_node_chk_219 (by omega) (by omega))))

private theorem s3_vext_all : ∀ i < 70293, (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) i = true := fun i hi =>
  if h : i < 33800 then
    if h : i < 16412 then
      if h : i < 8125 then
        if h : i < 4736 then
          (if h : i < 1843 then (if h : i < 863 then checkRangeFast_sound s3_vext_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_1 (by omega) (by omega)) else (if h : i < 2825 then checkRangeFast_sound s3_vext_chk_2 (by omega) (by omega) else (if h : i < 3738 then checkRangeFast_sound s3_vext_chk_3 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_4 (by omega) (by omega))))
        else
          (if h : i < 6367 then (if h : i < 5734 then checkRangeFast_sound s3_vext_chk_5 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_6 (by omega) (by omega)) else (if h : i < 6765 then checkRangeFast_sound s3_vext_chk_7 (by omega) (by omega) else (if h : i < 7382 then checkRangeFast_sound s3_vext_chk_8 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_9 (by omega) (by omega))))
      else
        if h : i < 12468 then
          (if h : i < 9844 then (if h : i < 9034 then checkRangeFast_sound s3_vext_chk_10 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_11 (by omega) (by omega)) else (if h : i < 10796 then checkRangeFast_sound s3_vext_chk_12 (by omega) (by omega) else (if h : i < 11764 then checkRangeFast_sound s3_vext_chk_13 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_14 (by omega) (by omega))))
        else
          (if h : i < 13883 then (if h : i < 13387 then checkRangeFast_sound s3_vext_chk_15 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_16 (by omega) (by omega)) else (if h : i < 14524 then checkRangeFast_sound s3_vext_chk_17 (by omega) (by omega) else (if h : i < 15414 then checkRangeFast_sound s3_vext_chk_18 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_19 (by omega) (by omega))))
    else
      if h : i < 24846 then
        if h : i < 21085 then
          (if h : i < 18405 then (if h : i < 17408 then checkRangeFast_sound s3_vext_chk_20 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_21 (by omega) (by omega)) else (if h : i < 19326 then checkRangeFast_sound s3_vext_chk_22 (by omega) (by omega) else (if h : i < 20150 then checkRangeFast_sound s3_vext_chk_23 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_24 (by omega) (by omega))))
        else
          (if h : i < 22764 then (if h : i < 21866 then checkRangeFast_sound s3_vext_chk_25 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_26 (by omega) (by omega)) else (if h : i < 23735 then checkRangeFast_sound s3_vext_chk_27 (by omega) (by omega) else (if h : i < 24265 then checkRangeFast_sound s3_vext_chk_28 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_29 (by omega) (by omega))))
      else
        if h : i < 29120 then
          (if h : i < 26730 then (if h : i < 25764 then checkRangeFast_sound s3_vext_chk_30 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_31 (by omega) (by omega)) else (if h : i < 27685 then checkRangeFast_sound s3_vext_chk_32 (by omega) (by omega) else (if h : i < 28552 then checkRangeFast_sound s3_vext_chk_33 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_34 (by omega) (by omega))))
        else
          (if h : i < 31399 then (if h : i < 29747 then checkRangeFast_sound s3_vext_chk_35 (by omega) (by omega) else (if h : i < 30402 then checkRangeFast_sound s3_vext_chk_36 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_37 (by omega) (by omega))) else (if h : i < 32396 then checkRangeFast_sound s3_vext_chk_38 (by omega) (by omega) else (if h : i < 33151 then checkRangeFast_sound s3_vext_chk_39 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_40 (by omega) (by omega))))
  else
    if h : i < 51312 then
      if h : i < 42898 then
        if h : i < 38464 then
          (if h : i < 35657 then (if h : i < 34677 then checkRangeFast_sound s3_vext_chk_41 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_42 (by omega) (by omega)) else (if h : i < 36602 then checkRangeFast_sound s3_vext_chk_43 (by omega) (by omega) else (if h : i < 37509 then checkRangeFast_sound s3_vext_chk_44 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_45 (by omega) (by omega))))
        else
          (if h : i < 39912 then (if h : i < 39126 then checkRangeFast_sound s3_vext_chk_46 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_47 (by omega) (by omega)) else (if h : i < 40905 then checkRangeFast_sound s3_vext_chk_48 (by omega) (by omega) else (if h : i < 41901 then checkRangeFast_sound s3_vext_chk_49 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_50 (by omega) (by omega))))
      else
        if h : i < 47188 then
          (if h : i < 44623 then (if h : i < 43767 then checkRangeFast_sound s3_vext_chk_51 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_52 (by omega) (by omega)) else (if h : i < 45572 then checkRangeFast_sound s3_vext_chk_53 (by omega) (by omega) else (if h : i < 46494 then checkRangeFast_sound s3_vext_chk_54 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_55 (by omega) (by omega))))
        else
          (if h : i < 48890 then (if h : i < 47920 then checkRangeFast_sound s3_vext_chk_56 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_57 (by omega) (by omega)) else (if h : i < 49652 then checkRangeFast_sound s3_vext_chk_58 (by omega) (by omega) else (if h : i < 50613 then checkRangeFast_sound s3_vext_chk_59 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_60 (by omega) (by omega))))
    else
      if h : i < 59639 then
        if h : i < 55391 then
          (if h : i < 52904 then (if h : i < 51911 then checkRangeFast_sound s3_vext_chk_61 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_62 (by omega) (by omega)) else (if h : i < 53633 then checkRangeFast_sound s3_vext_chk_63 (by omega) (by omega) else (if h : i < 54408 then checkRangeFast_sound s3_vext_chk_64 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_65 (by omega) (by omega))))
        else
          (if h : i < 57353 then (if h : i < 56380 then checkRangeFast_sound s3_vext_chk_66 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_67 (by omega) (by omega)) else (if h : i < 58206 then checkRangeFast_sound s3_vext_chk_68 (by omega) (by omega) else (if h : i < 58842 then checkRangeFast_sound s3_vext_chk_69 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_70 (by omega) (by omega))))
      else
        if h : i < 64453 then
          (if h : i < 61476 then (if h : i < 60479 then checkRangeFast_sound s3_vext_chk_71 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_72 (by omega) (by omega)) else (if h : i < 62473 then checkRangeFast_sound s3_vext_chk_73 (by omega) (by omega) else (if h : i < 63457 then checkRangeFast_sound s3_vext_chk_74 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_75 (by omega) (by omega))))
        else
          (if h : i < 67305 then (if h : i < 65450 then checkRangeFast_sound s3_vext_chk_76 (by omega) (by omega) else (if h : i < 66378 then checkRangeFast_sound s3_vext_chk_77 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_78 (by omega) (by omega))) else (if h : i < 68301 then checkRangeFast_sound s3_vext_chk_79 (by omega) (by omega) else (if h : i < 69297 then checkRangeFast_sound s3_vext_chk_80 (by omega) (by omega) else checkRangeFast_sound s3_vext_chk_81 (by omega) (by omega))))

private theorem s3_eo6_all : ∀ i < 4054, (s3_checkExtO6At) i = true := fun i hi =>
  if h : i < 2445 then
    if h : i < 1488 then
      if h : i < 764 then
        if h : i < 419 then
          (if h : i < 208 then (if h : i < 96 then checkRangeFast_sound s3_eo6_chk_0 (by omega) (by omega) else (if h : i < 174 then checkRangeFast_sound s3_eo6_chk_1 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_2 (by omega) (by omega))) else (if h : i < 256 then checkRangeFast_sound s3_eo6_chk_3 (by omega) (by omega) else (if h : i < 338 then checkRangeFast_sound s3_eo6_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_5 (by omega) (by omega))))
        else
          (if h : i < 553 then (if h : i < 452 then checkRangeFast_sound s3_eo6_chk_6 (by omega) (by omega) else (if h : i < 507 then checkRangeFast_sound s3_eo6_chk_7 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_8 (by omega) (by omega))) else (if h : i < 691 then (if h : i < 634 then checkRangeFast_sound s3_eo6_chk_9 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_10 (by omega) (by omega)) else (if h : i < 743 then checkRangeFast_sound s3_eo6_chk_11 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_12 (by omega) (by omega))))
      else
        if h : i < 1140 then
          (if h : i < 921 then (if h : i < 817 then checkRangeFast_sound s3_eo6_chk_13 (by omega) (by omega) else (if h : i < 851 then checkRangeFast_sound s3_eo6_chk_14 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_15 (by omega) (by omega))) else (if h : i < 1013 then (if h : i < 978 then checkRangeFast_sound s3_eo6_chk_16 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_17 (by omega) (by omega)) else (if h : i < 1088 then checkRangeFast_sound s3_eo6_chk_18 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_19 (by omega) (by omega))))
        else
          (if h : i < 1314 then (if h : i < 1189 then checkRangeFast_sound s3_eo6_chk_20 (by omega) (by omega) else (if h : i < 1257 then checkRangeFast_sound s3_eo6_chk_21 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_22 (by omega) (by omega))) else (if h : i < 1380 then (if h : i < 1347 then checkRangeFast_sound s3_eo6_chk_23 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_24 (by omega) (by omega)) else (if h : i < 1443 then checkRangeFast_sound s3_eo6_chk_25 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_26 (by omega) (by omega))))
    else
      if h : i < 2060 then
        if h : i < 1801 then
          (if h : i < 1613 then (if h : i < 1514 then checkRangeFast_sound s3_eo6_chk_27 (by omega) (by omega) else (if h : i < 1575 then checkRangeFast_sound s3_eo6_chk_28 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_29 (by omega) (by omega))) else (if h : i < 1712 then (if h : i < 1667 then checkRangeFast_sound s3_eo6_chk_30 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_31 (by omega) (by omega)) else (if h : i < 1744 then checkRangeFast_sound s3_eo6_chk_32 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_33 (by omega) (by omega))))
        else
          (if h : i < 1904 then (if h : i < 1842 then checkRangeFast_sound s3_eo6_chk_34 (by omega) (by omega) else (if h : i < 1889 then checkRangeFast_sound s3_eo6_chk_35 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_36 (by omega) (by omega))) else (if h : i < 1969 then (if h : i < 1941 then checkRangeFast_sound s3_eo6_chk_37 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_38 (by omega) (by omega)) else (if h : i < 2020 then checkRangeFast_sound s3_eo6_chk_39 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_40 (by omega) (by omega))))
      else
        if h : i < 2256 then
          (if h : i < 2144 then (if h : i < 2072 then checkRangeFast_sound s3_eo6_chk_41 (by omega) (by omega) else (if h : i < 2122 then checkRangeFast_sound s3_eo6_chk_42 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_43 (by omega) (by omega))) else (if h : i < 2205 then (if h : i < 2185 then checkRangeFast_sound s3_eo6_chk_44 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_45 (by omega) (by omega)) else (if h : i < 2239 then checkRangeFast_sound s3_eo6_chk_46 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_47 (by omega) (by omega))))
        else
          (if h : i < 2353 then (if h : i < 2308 then checkRangeFast_sound s3_eo6_chk_48 (by omega) (by omega) else (if h : i < 2335 then checkRangeFast_sound s3_eo6_chk_49 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_50 (by omega) (by omega))) else (if h : i < 2403 then (if h : i < 2395 then checkRangeFast_sound s3_eo6_chk_51 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_52 (by omega) (by omega)) else (if h : i < 2423 then checkRangeFast_sound s3_eo6_chk_53 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_54 (by omega) (by omega))))
  else
    if h : i < 3272 then
      if h : i < 2905 then
        if h : i < 2659 then
          (if h : i < 2557 then (if h : i < 2468 then checkRangeFast_sound s3_eo6_chk_55 (by omega) (by omega) else (if h : i < 2517 then checkRangeFast_sound s3_eo6_chk_56 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_57 (by omega) (by omega))) else (if h : i < 2576 then checkRangeFast_sound s3_eo6_chk_58 (by omega) (by omega) else (if h : i < 2630 then checkRangeFast_sound s3_eo6_chk_59 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_60 (by omega) (by omega))))
        else
          (if h : i < 2758 then (if h : i < 2704 then checkRangeFast_sound s3_eo6_chk_61 (by omega) (by omega) else (if h : i < 2721 then checkRangeFast_sound s3_eo6_chk_62 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_63 (by omega) (by omega))) else (if h : i < 2838 then (if h : i < 2783 then checkRangeFast_sound s3_eo6_chk_64 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_65 (by omega) (by omega)) else (if h : i < 2869 then checkRangeFast_sound s3_eo6_chk_66 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_67 (by omega) (by omega))))
      else
        if h : i < 3093 then
          (if h : i < 2967 then (if h : i < 2916 then checkRangeFast_sound s3_eo6_chk_68 (by omega) (by omega) else (if h : i < 2948 then checkRangeFast_sound s3_eo6_chk_69 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_70 (by omega) (by omega))) else (if h : i < 3043 then (if h : i < 3012 then checkRangeFast_sound s3_eo6_chk_71 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_72 (by omega) (by omega)) else (if h : i < 3056 then checkRangeFast_sound s3_eo6_chk_73 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_74 (by omega) (by omega))))
        else
          (if h : i < 3173 then (if h : i < 3124 then checkRangeFast_sound s3_eo6_chk_75 (by omega) (by omega) else (if h : i < 3146 then checkRangeFast_sound s3_eo6_chk_76 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_77 (by omega) (by omega))) else (if h : i < 3228 then (if h : i < 3190 then checkRangeFast_sound s3_eo6_chk_78 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_79 (by omega) (by omega)) else (if h : i < 3259 then checkRangeFast_sound s3_eo6_chk_80 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_81 (by omega) (by omega))))
    else
      if h : i < 3706 then
        if h : i < 3480 then
          (if h : i < 3342 then (if h : i < 3290 then checkRangeFast_sound s3_eo6_chk_82 (by omega) (by omega) else (if h : i < 3303 then checkRangeFast_sound s3_eo6_chk_83 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_84 (by omega) (by omega))) else (if h : i < 3400 then (if h : i < 3363 then checkRangeFast_sound s3_eo6_chk_85 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_86 (by omega) (by omega)) else (if h : i < 3439 then checkRangeFast_sound s3_eo6_chk_87 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_88 (by omega) (by omega))))
        else
          (if h : i < 3562 then (if h : i < 3505 then checkRangeFast_sound s3_eo6_chk_89 (by omega) (by omega) else (if h : i < 3546 then checkRangeFast_sound s3_eo6_chk_90 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_91 (by omega) (by omega))) else (if h : i < 3635 then (if h : i < 3579 then checkRangeFast_sound s3_eo6_chk_92 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_93 (by omega) (by omega)) else (if h : i < 3661 then checkRangeFast_sound s3_eo6_chk_94 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_95 (by omega) (by omega))))
      else
        if h : i < 3909 then
          (if h : i < 3785 then (if h : i < 3734 then checkRangeFast_sound s3_eo6_chk_96 (by omega) (by omega) else (if h : i < 3750 then checkRangeFast_sound s3_eo6_chk_97 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_98 (by omega) (by omega))) else (if h : i < 3832 then (if h : i < 3805 then checkRangeFast_sound s3_eo6_chk_99 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_100 (by omega) (by omega)) else (if h : i < 3884 then checkRangeFast_sound s3_eo6_chk_101 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_102 (by omega) (by omega))))
        else
          (if h : i < 3970 then (if h : i < 3952 then checkRangeFast_sound s3_eo6_chk_103 (by omega) (by omega) else (if h : i < 3960 then checkRangeFast_sound s3_eo6_chk_104 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_105 (by omega) (by omega))) else (if h : i < 4011 then (if h : i < 4000 then checkRangeFast_sound s3_eo6_chk_106 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_107 (by omega) (by omega)) else (if h : i < 4026 then checkRangeFast_sound s3_eo6_chk_108 (by omega) (by omega) else checkRangeFast_sound s3_eo6_chk_109 (by omega) (by omega))))

private theorem s3_m5_all : ∀ i < 4470, (s3_checkMid5At) i = true := fun i hi =>
  if h : i < 2833 then
    if h : i < 1931 then
      if h : i < 1458 then
        if h : i < 843 then
          if h : i < 421 then
            if h : i < 221 then
              (if h : i < 107 then (if h : i < 39 then checkRangeFast_sound s3_m5_chk_0 (by omega) (by omega) else (if h : i < 79 then checkRangeFast_sound s3_m5_chk_1 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_2 (by omega) (by omega))) else (if h : i < 143 then checkRangeFast_sound s3_m5_chk_3 (by omega) (by omega) else (if h : i < 182 then checkRangeFast_sound s3_m5_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_5 (by omega) (by omega))))
            else
              (if h : i < 319 then (if h : i < 245 then checkRangeFast_sound s3_m5_chk_6 (by omega) (by omega) else (if h : i < 286 then checkRangeFast_sound s3_m5_chk_7 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_8 (by omega) (by omega))) else (if h : i < 355 then checkRangeFast_sound s3_m5_chk_9 (by omega) (by omega) else (if h : i < 386 then checkRangeFast_sound s3_m5_chk_10 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_11 (by omega) (by omega))))
          else
            if h : i < 635 then
              (if h : i < 529 then (if h : i < 456 then checkRangeFast_sound s3_m5_chk_12 (by omega) (by omega) else (if h : i < 492 then checkRangeFast_sound s3_m5_chk_13 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_14 (by omega) (by omega))) else (if h : i < 564 then checkRangeFast_sound s3_m5_chk_15 (by omega) (by omega) else (if h : i < 596 then checkRangeFast_sound s3_m5_chk_16 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_17 (by omega) (by omega))))
            else
              (if h : i < 739 then (if h : i < 674 then checkRangeFast_sound s3_m5_chk_18 (by omega) (by omega) else (if h : i < 702 then checkRangeFast_sound s3_m5_chk_19 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_20 (by omega) (by omega))) else (if h : i < 773 then checkRangeFast_sound s3_m5_chk_21 (by omega) (by omega) else (if h : i < 806 then checkRangeFast_sound s3_m5_chk_22 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_23 (by omega) (by omega))))
        else
          if h : i < 1260 then
            if h : i < 1058 then
              (if h : i < 951 then (if h : i < 876 then checkRangeFast_sound s3_m5_chk_24 (by omega) (by omega) else (if h : i < 911 then checkRangeFast_sound s3_m5_chk_25 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_26 (by omega) (by omega))) else (if h : i < 977 then checkRangeFast_sound s3_m5_chk_27 (by omega) (by omega) else (if h : i < 1019 then checkRangeFast_sound s3_m5_chk_28 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_29 (by omega) (by omega))))
            else
              (if h : i < 1157 then (if h : i < 1086 then checkRangeFast_sound s3_m5_chk_30 (by omega) (by omega) else (if h : i < 1123 then checkRangeFast_sound s3_m5_chk_31 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_32 (by omega) (by omega))) else (if h : i < 1190 then checkRangeFast_sound s3_m5_chk_33 (by omega) (by omega) else (if h : i < 1227 then checkRangeFast_sound s3_m5_chk_34 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_35 (by omega) (by omega))))
          else
            if h : i < 1396 then
              (if h : i < 1361 then (if h : i < 1295 then checkRangeFast_sound s3_m5_chk_36 (by omega) (by omega) else (if h : i < 1335 then checkRangeFast_sound s3_m5_chk_37 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_38 (by omega) (by omega))) else (if h : i < 1375 then checkRangeFast_sound s3_m5_chk_39 (by omega) (by omega) else (if h : i < 1386 then checkRangeFast_sound s3_m5_chk_40 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_41 (by omega) (by omega))))
            else
              (if h : i < 1425 then (if h : i < 1404 then checkRangeFast_sound s3_m5_chk_42 (by omega) (by omega) else (if h : i < 1414 then checkRangeFast_sound s3_m5_chk_43 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_44 (by omega) (by omega))) else (if h : i < 1447 then (if h : i < 1436 then checkRangeFast_sound s3_m5_chk_45 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_46 (by omega) (by omega)) else (if h : i < 1451 then checkRangeFast_sound s3_m5_chk_47 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_48 (by omega) (by omega))))
      else
        if h : i < 1690 then
          if h : i < 1573 then
            if h : i < 1516 then
              (if h : i < 1487 then (if h : i < 1465 then checkRangeFast_sound s3_m5_chk_49 (by omega) (by omega) else (if h : i < 1477 then checkRangeFast_sound s3_m5_chk_50 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_51 (by omega) (by omega))) else (if h : i < 1496 then checkRangeFast_sound s3_m5_chk_52 (by omega) (by omega) else (if h : i < 1506 then checkRangeFast_sound s3_m5_chk_53 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_54 (by omega) (by omega))))
            else
              (if h : i < 1543 then (if h : i < 1522 then checkRangeFast_sound s3_m5_chk_55 (by omega) (by omega) else (if h : i < 1534 then checkRangeFast_sound s3_m5_chk_56 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_57 (by omega) (by omega))) else (if h : i < 1554 then checkRangeFast_sound s3_m5_chk_58 (by omega) (by omega) else (if h : i < 1564 then checkRangeFast_sound s3_m5_chk_59 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_60 (by omega) (by omega))))
          else
            if h : i < 1624 then
              (if h : i < 1605 then (if h : i < 1583 then checkRangeFast_sound s3_m5_chk_61 (by omega) (by omega) else (if h : i < 1594 then checkRangeFast_sound s3_m5_chk_62 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_63 (by omega) (by omega))) else (if h : i < 1612 then checkRangeFast_sound s3_m5_chk_64 (by omega) (by omega) else (if h : i < 1616 then checkRangeFast_sound s3_m5_chk_65 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_66 (by omega) (by omega))))
            else
              (if h : i < 1655 then (if h : i < 1633 then checkRangeFast_sound s3_m5_chk_67 (by omega) (by omega) else (if h : i < 1644 then checkRangeFast_sound s3_m5_chk_68 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_69 (by omega) (by omega))) else (if h : i < 1676 then (if h : i < 1665 then checkRangeFast_sound s3_m5_chk_70 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_71 (by omega) (by omega)) else (if h : i < 1681 then checkRangeFast_sound s3_m5_chk_72 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_73 (by omega) (by omega))))
        else
          if h : i < 1803 then
            if h : i < 1751 then
              (if h : i < 1722 then (if h : i < 1701 then checkRangeFast_sound s3_m5_chk_74 (by omega) (by omega) else (if h : i < 1712 then checkRangeFast_sound s3_m5_chk_75 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_76 (by omega) (by omega))) else (if h : i < 1730 then checkRangeFast_sound s3_m5_chk_77 (by omega) (by omega) else (if h : i < 1740 then checkRangeFast_sound s3_m5_chk_78 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_79 (by omega) (by omega))))
            else
              (if h : i < 1777 then (if h : i < 1762 then checkRangeFast_sound s3_m5_chk_80 (by omega) (by omega) else (if h : i < 1773 then checkRangeFast_sound s3_m5_chk_81 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_82 (by omega) (by omega))) else (if h : i < 1784 then checkRangeFast_sound s3_m5_chk_83 (by omega) (by omega) else (if h : i < 1791 then checkRangeFast_sound s3_m5_chk_84 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_85 (by omega) (by omega))))
          else
            if h : i < 1860 then
              (if h : i < 1832 then (if h : i < 1813 then checkRangeFast_sound s3_m5_chk_86 (by omega) (by omega) else (if h : i < 1822 then checkRangeFast_sound s3_m5_chk_87 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_88 (by omega) (by omega))) else (if h : i < 1842 then checkRangeFast_sound s3_m5_chk_89 (by omega) (by omega) else (if h : i < 1848 then checkRangeFast_sound s3_m5_chk_90 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_91 (by omega) (by omega))))
            else
              (if h : i < 1890 then (if h : i < 1869 then checkRangeFast_sound s3_m5_chk_92 (by omega) (by omega) else (if h : i < 1880 then checkRangeFast_sound s3_m5_chk_93 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_94 (by omega) (by omega))) else (if h : i < 1909 then (if h : i < 1899 then checkRangeFast_sound s3_m5_chk_95 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_96 (by omega) (by omega)) else (if h : i < 1920 then checkRangeFast_sound s3_m5_chk_97 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_98 (by omega) (by omega))))
    else
      if h : i < 2385 then
        if h : i < 2157 then
          if h : i < 2038 then
            if h : i < 1981 then
              (if h : i < 1950 then (if h : i < 1938 then checkRangeFast_sound s3_m5_chk_99 (by omega) (by omega) else (if h : i < 1942 then checkRangeFast_sound s3_m5_chk_100 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_101 (by omega) (by omega))) else (if h : i < 1959 then checkRangeFast_sound s3_m5_chk_102 (by omega) (by omega) else (if h : i < 1970 then checkRangeFast_sound s3_m5_chk_103 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_104 (by omega) (by omega))))
            else
              (if h : i < 2007 then (if h : i < 1991 then checkRangeFast_sound s3_m5_chk_105 (by omega) (by omega) else (if h : i < 2002 then checkRangeFast_sound s3_m5_chk_106 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_107 (by omega) (by omega))) else (if h : i < 2016 then checkRangeFast_sound s3_m5_chk_108 (by omega) (by omega) else (if h : i < 2027 then checkRangeFast_sound s3_m5_chk_109 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_110 (by omega) (by omega))))
          else
            if h : i < 2099 then
              (if h : i < 2066 then (if h : i < 2048 then checkRangeFast_sound s3_m5_chk_111 (by omega) (by omega) else (if h : i < 2056 then checkRangeFast_sound s3_m5_chk_112 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_113 (by omega) (by omega))) else (if h : i < 2077 then checkRangeFast_sound s3_m5_chk_114 (by omega) (by omega) else (if h : i < 2088 then checkRangeFast_sound s3_m5_chk_115 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_116 (by omega) (by omega))))
            else
              (if h : i < 2117 then (if h : i < 2103 then checkRangeFast_sound s3_m5_chk_117 (by omega) (by omega) else (if h : i < 2110 then checkRangeFast_sound s3_m5_chk_118 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_119 (by omega) (by omega))) else (if h : i < 2139 then (if h : i < 2129 then checkRangeFast_sound s3_m5_chk_120 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_121 (by omega) (by omega)) else (if h : i < 2147 then checkRangeFast_sound s3_m5_chk_122 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_123 (by omega) (by omega))))
        else
          if h : i < 2266 then
            if h : i < 2215 then
              (if h : i < 2186 then (if h : i < 2168 then checkRangeFast_sound s3_m5_chk_124 (by omega) (by omega) else (if h : i < 2174 then checkRangeFast_sound s3_m5_chk_125 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_126 (by omega) (by omega))) else (if h : i < 2194 then checkRangeFast_sound s3_m5_chk_127 (by omega) (by omega) else (if h : i < 2205 then checkRangeFast_sound s3_m5_chk_128 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_129 (by omega) (by omega))))
            else
              (if h : i < 2242 then (if h : i < 2222 then checkRangeFast_sound s3_m5_chk_130 (by omega) (by omega) else (if h : i < 2232 then checkRangeFast_sound s3_m5_chk_131 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_132 (by omega) (by omega))) else (if h : i < 2253 then checkRangeFast_sound s3_m5_chk_133 (by omega) (by omega) else (if h : i < 2262 then checkRangeFast_sound s3_m5_chk_134 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_135 (by omega) (by omega))))
          else
            if h : i < 2320 then
              (if h : i < 2292 then (if h : i < 2273 then checkRangeFast_sound s3_m5_chk_136 (by omega) (by omega) else (if h : i < 2280 then checkRangeFast_sound s3_m5_chk_137 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_138 (by omega) (by omega))) else (if h : i < 2302 then checkRangeFast_sound s3_m5_chk_139 (by omega) (by omega) else (if h : i < 2310 then checkRangeFast_sound s3_m5_chk_140 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_141 (by omega) (by omega))))
            else
              (if h : i < 2349 then (if h : i < 2331 then checkRangeFast_sound s3_m5_chk_142 (by omega) (by omega) else (if h : i < 2337 then checkRangeFast_sound s3_m5_chk_143 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_144 (by omega) (by omega))) else (if h : i < 2368 then (if h : i < 2357 then checkRangeFast_sound s3_m5_chk_145 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_146 (by omega) (by omega)) else (if h : i < 2378 then checkRangeFast_sound s3_m5_chk_147 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_148 (by omega) (by omega))))
      else
        if h : i < 2603 then
          if h : i < 2493 then
            if h : i < 2436 then
              (if h : i < 2416 then (if h : i < 2395 then checkRangeFast_sound s3_m5_chk_149 (by omega) (by omega) else (if h : i < 2405 then checkRangeFast_sound s3_m5_chk_150 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_151 (by omega) (by omega))) else (if h : i < 2425 then checkRangeFast_sound s3_m5_chk_152 (by omega) (by omega) else (if h : i < 2429 then checkRangeFast_sound s3_m5_chk_153 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_154 (by omega) (by omega))))
            else
              (if h : i < 2465 then (if h : i < 2443 then checkRangeFast_sound s3_m5_chk_155 (by omega) (by omega) else (if h : i < 2455 then checkRangeFast_sound s3_m5_chk_156 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_157 (by omega) (by omega))) else (if h : i < 2473 then checkRangeFast_sound s3_m5_chk_158 (by omega) (by omega) else (if h : i < 2483 then checkRangeFast_sound s3_m5_chk_159 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_160 (by omega) (by omega))))
          else
            if h : i < 2544 then
              (if h : i < 2516 then (if h : i < 2497 then checkRangeFast_sound s3_m5_chk_161 (by omega) (by omega) else (if h : i < 2506 then checkRangeFast_sound s3_m5_chk_162 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_163 (by omega) (by omega))) else (if h : i < 2526 then checkRangeFast_sound s3_m5_chk_164 (by omega) (by omega) else (if h : i < 2536 then checkRangeFast_sound s3_m5_chk_165 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_166 (by omega) (by omega))))
            else
              (if h : i < 2575 then (if h : i < 2553 then checkRangeFast_sound s3_m5_chk_167 (by omega) (by omega) else (if h : i < 2565 then checkRangeFast_sound s3_m5_chk_168 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_169 (by omega) (by omega))) else (if h : i < 2591 then (if h : i < 2586 then checkRangeFast_sound s3_m5_chk_170 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_171 (by omega) (by omega)) else (if h : i < 2595 then checkRangeFast_sound s3_m5_chk_172 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_173 (by omega) (by omega))))
        else
          if h : i < 2715 then
            if h : i < 2659 then
              (if h : i < 2633 then (if h : i < 2612 then checkRangeFast_sound s3_m5_chk_174 (by omega) (by omega) else (if h : i < 2623 then checkRangeFast_sound s3_m5_chk_175 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_176 (by omega) (by omega))) else (if h : i < 2643 then checkRangeFast_sound s3_m5_chk_177 (by omega) (by omega) else (if h : i < 2653 then checkRangeFast_sound s3_m5_chk_178 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_179 (by omega) (by omega))))
            else
              (if h : i < 2688 then (if h : i < 2667 then checkRangeFast_sound s3_m5_chk_180 (by omega) (by omega) else (if h : i < 2678 then checkRangeFast_sound s3_m5_chk_181 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_182 (by omega) (by omega))) else (if h : i < 2698 then checkRangeFast_sound s3_m5_chk_183 (by omega) (by omega) else (if h : i < 2706 then checkRangeFast_sound s3_m5_chk_184 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_185 (by omega) (by omega))))
          else
            if h : i < 2765 then
              (if h : i < 2746 then (if h : i < 2726 then checkRangeFast_sound s3_m5_chk_186 (by omega) (by omega) else (if h : i < 2736 then checkRangeFast_sound s3_m5_chk_187 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_188 (by omega) (by omega))) else (if h : i < 2753 then checkRangeFast_sound s3_m5_chk_189 (by omega) (by omega) else (if h : i < 2757 then checkRangeFast_sound s3_m5_chk_190 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_191 (by omega) (by omega))))
            else
              (if h : i < 2795 then (if h : i < 2774 then checkRangeFast_sound s3_m5_chk_192 (by omega) (by omega) else (if h : i < 2785 then checkRangeFast_sound s3_m5_chk_193 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_194 (by omega) (by omega))) else (if h : i < 2813 then (if h : i < 2805 then checkRangeFast_sound s3_m5_chk_195 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_196 (by omega) (by omega)) else (if h : i < 2822 then checkRangeFast_sound s3_m5_chk_197 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_198 (by omega) (by omega))))
  else
    if h : i < 3693 then
      if h : i < 3265 then
        if h : i < 3044 then
          if h : i < 2938 then
            if h : i < 2880 then
              (if h : i < 2859 then (if h : i < 2843 then checkRangeFast_sound s3_m5_chk_199 (by omega) (by omega) else (if h : i < 2854 then checkRangeFast_sound s3_m5_chk_200 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_201 (by omega) (by omega))) else (if h : i < 2863 then checkRangeFast_sound s3_m5_chk_202 (by omega) (by omega) else (if h : i < 2871 then checkRangeFast_sound s3_m5_chk_203 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_204 (by omega) (by omega))))
            else
              (if h : i < 2911 then (if h : i < 2891 then checkRangeFast_sound s3_m5_chk_205 (by omega) (by omega) else (if h : i < 2901 then checkRangeFast_sound s3_m5_chk_206 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_207 (by omega) (by omega))) else (if h : i < 2918 then checkRangeFast_sound s3_m5_chk_208 (by omega) (by omega) else (if h : i < 2927 then checkRangeFast_sound s3_m5_chk_209 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_210 (by omega) (by omega))))
          else
            if h : i < 2986 then
              (if h : i < 2965 then (if h : i < 2948 then checkRangeFast_sound s3_m5_chk_211 (by omega) (by omega) else (if h : i < 2958 then checkRangeFast_sound s3_m5_chk_212 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_213 (by omega) (by omega))) else (if h : i < 2969 then checkRangeFast_sound s3_m5_chk_214 (by omega) (by omega) else (if h : i < 2977 then checkRangeFast_sound s3_m5_chk_215 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_216 (by omega) (by omega))))
            else
              (if h : i < 3017 then (if h : i < 2997 then checkRangeFast_sound s3_m5_chk_217 (by omega) (by omega) else (if h : i < 3007 then checkRangeFast_sound s3_m5_chk_218 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_219 (by omega) (by omega))) else (if h : i < 3024 then checkRangeFast_sound s3_m5_chk_220 (by omega) (by omega) else (if h : i < 3033 then checkRangeFast_sound s3_m5_chk_221 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_222 (by omega) (by omega))))
        else
          if h : i < 3150 then
            if h : i < 3092 then
              (if h : i < 3071 then (if h : i < 3054 then checkRangeFast_sound s3_m5_chk_223 (by omega) (by omega) else (if h : i < 3064 then checkRangeFast_sound s3_m5_chk_224 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_225 (by omega) (by omega))) else (if h : i < 3075 then checkRangeFast_sound s3_m5_chk_226 (by omega) (by omega) else (if h : i < 3083 then checkRangeFast_sound s3_m5_chk_227 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_228 (by omega) (by omega))))
            else
              (if h : i < 3123 then (if h : i < 3103 then checkRangeFast_sound s3_m5_chk_229 (by omega) (by omega) else (if h : i < 3113 then checkRangeFast_sound s3_m5_chk_230 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_231 (by omega) (by omega))) else (if h : i < 3130 then checkRangeFast_sound s3_m5_chk_232 (by omega) (by omega) else (if h : i < 3139 then checkRangeFast_sound s3_m5_chk_233 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_234 (by omega) (by omega))))
          else
            if h : i < 3198 then
              (if h : i < 3177 then (if h : i < 3160 then checkRangeFast_sound s3_m5_chk_235 (by omega) (by omega) else (if h : i < 3170 then checkRangeFast_sound s3_m5_chk_236 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_237 (by omega) (by omega))) else (if h : i < 3181 then checkRangeFast_sound s3_m5_chk_238 (by omega) (by omega) else (if h : i < 3189 then checkRangeFast_sound s3_m5_chk_239 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_240 (by omega) (by omega))))
            else
              (if h : i < 3229 then (if h : i < 3209 then checkRangeFast_sound s3_m5_chk_241 (by omega) (by omega) else (if h : i < 3219 then checkRangeFast_sound s3_m5_chk_242 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_243 (by omega) (by omega))) else (if h : i < 3245 then (if h : i < 3236 then checkRangeFast_sound s3_m5_chk_244 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_245 (by omega) (by omega)) else (if h : i < 3255 then checkRangeFast_sound s3_m5_chk_246 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_247 (by omega) (by omega))))
      else
        if h : i < 3479 then
          if h : i < 3366 then
            if h : i < 3312 then
              (if h : i < 3285 then (if h : i < 3275 then checkRangeFast_sound s3_m5_chk_248 (by omega) (by omega) else (if h : i < 3282 then checkRangeFast_sound s3_m5_chk_249 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_250 (by omega) (by omega))) else (if h : i < 3293 then checkRangeFast_sound s3_m5_chk_251 (by omega) (by omega) else (if h : i < 3301 then checkRangeFast_sound s3_m5_chk_252 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_253 (by omega) (by omega))))
            else
              (if h : i < 3340 then (if h : i < 3320 then checkRangeFast_sound s3_m5_chk_254 (by omega) (by omega) else (if h : i < 3330 then checkRangeFast_sound s3_m5_chk_255 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_256 (by omega) (by omega))) else (if h : i < 3346 then checkRangeFast_sound s3_m5_chk_257 (by omega) (by omega) else (if h : i < 3355 then checkRangeFast_sound s3_m5_chk_258 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_259 (by omega) (by omega))))
          else
            if h : i < 3413 then
              (if h : i < 3390 then (if h : i < 3376 then checkRangeFast_sound s3_m5_chk_260 (by omega) (by omega) else (if h : i < 3386 then checkRangeFast_sound s3_m5_chk_261 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_262 (by omega) (by omega))) else (if h : i < 3396 then checkRangeFast_sound s3_m5_chk_263 (by omega) (by omega) else (if h : i < 3402 then checkRangeFast_sound s3_m5_chk_264 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_265 (by omega) (by omega))))
            else
              (if h : i < 3442 then (if h : i < 3422 then checkRangeFast_sound s3_m5_chk_266 (by omega) (by omega) else (if h : i < 3432 then checkRangeFast_sound s3_m5_chk_267 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_268 (by omega) (by omega))) else (if h : i < 3458 then (if h : i < 3449 then checkRangeFast_sound s3_m5_chk_269 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_270 (by omega) (by omega)) else (if h : i < 3469 then checkRangeFast_sound s3_m5_chk_271 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_272 (by omega) (by omega))))
        else
          if h : i < 3583 then
            if h : i < 3527 then
              (if h : i < 3499 then (if h : i < 3489 then checkRangeFast_sound s3_m5_chk_273 (by omega) (by omega) else (if h : i < 3495 then checkRangeFast_sound s3_m5_chk_274 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_275 (by omega) (by omega))) else (if h : i < 3507 then checkRangeFast_sound s3_m5_chk_276 (by omega) (by omega) else (if h : i < 3516 then checkRangeFast_sound s3_m5_chk_277 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_278 (by omega) (by omega))))
            else
              (if h : i < 3554 then (if h : i < 3537 then checkRangeFast_sound s3_m5_chk_279 (by omega) (by omega) else (if h : i < 3547 then checkRangeFast_sound s3_m5_chk_280 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_281 (by omega) (by omega))) else (if h : i < 3563 then checkRangeFast_sound s3_m5_chk_282 (by omega) (by omega) else (if h : i < 3573 then checkRangeFast_sound s3_m5_chk_283 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_284 (by omega) (by omega))))
          else
            if h : i < 3630 then
              (if h : i < 3603 then (if h : i < 3593 then checkRangeFast_sound s3_m5_chk_285 (by omega) (by omega) else (if h : i < 3600 then checkRangeFast_sound s3_m5_chk_286 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_287 (by omega) (by omega))) else (if h : i < 3611 then checkRangeFast_sound s3_m5_chk_288 (by omega) (by omega) else (if h : i < 3619 then checkRangeFast_sound s3_m5_chk_289 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_290 (by omega) (by omega))))
            else
              (if h : i < 3658 then (if h : i < 3638 then checkRangeFast_sound s3_m5_chk_291 (by omega) (by omega) else (if h : i < 3648 then checkRangeFast_sound s3_m5_chk_292 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_293 (by omega) (by omega))) else (if h : i < 3673 then (if h : i < 3664 then checkRangeFast_sound s3_m5_chk_294 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_295 (by omega) (by omega)) else (if h : i < 3683 then checkRangeFast_sound s3_m5_chk_296 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_297 (by omega) (by omega))))
    else
      if h : i < 4106 then
        if h : i < 3903 then
          if h : i < 3791 then
            if h : i < 3737 then
              (if h : i < 3710 then (if h : i < 3703 then checkRangeFast_sound s3_m5_chk_298 (by omega) (by omega) else (if h : i < 3707 then checkRangeFast_sound s3_m5_chk_299 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_300 (by omega) (by omega))) else (if h : i < 3718 then checkRangeFast_sound s3_m5_chk_301 (by omega) (by omega) else (if h : i < 3726 then checkRangeFast_sound s3_m5_chk_302 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_303 (by omega) (by omega))))
            else
              (if h : i < 3765 then (if h : i < 3746 then checkRangeFast_sound s3_m5_chk_304 (by omega) (by omega) else (if h : i < 3756 then checkRangeFast_sound s3_m5_chk_305 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_306 (by omega) (by omega))) else (if h : i < 3773 then checkRangeFast_sound s3_m5_chk_307 (by omega) (by omega) else (if h : i < 3782 then checkRangeFast_sound s3_m5_chk_308 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_309 (by omega) (by omega))))
          else
            if h : i < 3837 then
              (if h : i < 3814 then (if h : i < 3801 then checkRangeFast_sound s3_m5_chk_310 (by omega) (by omega) else (if h : i < 3811 then checkRangeFast_sound s3_m5_chk_311 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_312 (by omega) (by omega))) else (if h : i < 3820 then checkRangeFast_sound s3_m5_chk_313 (by omega) (by omega) else (if h : i < 3826 then checkRangeFast_sound s3_m5_chk_314 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_315 (by omega) (by omega))))
            else
              (if h : i < 3866 then (if h : i < 3846 then checkRangeFast_sound s3_m5_chk_316 (by omega) (by omega) else (if h : i < 3856 then checkRangeFast_sound s3_m5_chk_317 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_318 (by omega) (by omega))) else (if h : i < 3882 then (if h : i < 3873 then checkRangeFast_sound s3_m5_chk_319 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_320 (by omega) (by omega)) else (if h : i < 3893 then checkRangeFast_sound s3_m5_chk_321 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_322 (by omega) (by omega))))
        else
          if h : i < 4000 then
            if h : i < 3949 then
              (if h : i < 3922 then (if h : i < 3913 then checkRangeFast_sound s3_m5_chk_323 (by omega) (by omega) else (if h : i < 3919 then checkRangeFast_sound s3_m5_chk_324 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_325 (by omega) (by omega))) else (if h : i < 3930 then checkRangeFast_sound s3_m5_chk_326 (by omega) (by omega) else (if h : i < 3938 then checkRangeFast_sound s3_m5_chk_327 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_328 (by omega) (by omega))))
            else
              (if h : i < 3975 then (if h : i < 3957 then checkRangeFast_sound s3_m5_chk_329 (by omega) (by omega) else (if h : i < 3966 then checkRangeFast_sound s3_m5_chk_330 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_331 (by omega) (by omega))) else (if h : i < 3981 then checkRangeFast_sound s3_m5_chk_332 (by omega) (by omega) else (if h : i < 3990 then checkRangeFast_sound s3_m5_chk_333 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_334 (by omega) (by omega))))
          else
            if h : i < 4044 then
              (if h : i < 4025 then (if h : i < 4010 then checkRangeFast_sound s3_m5_chk_335 (by omega) (by omega) else (if h : i < 4020 then checkRangeFast_sound s3_m5_chk_336 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_337 (by omega) (by omega))) else (if h : i < 4028 then checkRangeFast_sound s3_m5_chk_338 (by omega) (by omega) else (if h : i < 4036 then checkRangeFast_sound s3_m5_chk_339 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_340 (by omega) (by omega))))
            else
              (if h : i < 4072 then (if h : i < 4055 then checkRangeFast_sound s3_m5_chk_341 (by omega) (by omega) else (if h : i < 4063 then checkRangeFast_sound s3_m5_chk_342 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_343 (by omega) (by omega))) else (if h : i < 4087 then (if h : i < 4081 then checkRangeFast_sound s3_m5_chk_344 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_345 (by omega) (by omega)) else (if h : i < 4096 then checkRangeFast_sound s3_m5_chk_346 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_347 (by omega) (by omega))))
      else
        if h : i < 4298 then
          if h : i < 4200 then
            if h : i < 4150 then
              (if h : i < 4131 then (if h : i < 4116 then checkRangeFast_sound s3_m5_chk_348 (by omega) (by omega) else (if h : i < 4126 then checkRangeFast_sound s3_m5_chk_349 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_350 (by omega) (by omega))) else (if h : i < 4134 then checkRangeFast_sound s3_m5_chk_351 (by omega) (by omega) else (if h : i < 4142 then checkRangeFast_sound s3_m5_chk_352 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_353 (by omega) (by omega))))
            else
              (if h : i < 4178 then (if h : i < 4161 then checkRangeFast_sound s3_m5_chk_354 (by omega) (by omega) else (if h : i < 4169 then checkRangeFast_sound s3_m5_chk_355 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_356 (by omega) (by omega))) else (if h : i < 4187 then checkRangeFast_sound s3_m5_chk_357 (by omega) (by omega) else (if h : i < 4192 then checkRangeFast_sound s3_m5_chk_358 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_359 (by omega) (by omega))))
          else
            if h : i < 4243 then
              (if h : i < 4228 then (if h : i < 4210 then checkRangeFast_sound s3_m5_chk_360 (by omega) (by omega) else (if h : i < 4219 then checkRangeFast_sound s3_m5_chk_361 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_362 (by omega) (by omega))) else (if h : i < 4235 then checkRangeFast_sound s3_m5_chk_363 (by omega) (by omega) else (if h : i < 4238 then checkRangeFast_sound s3_m5_chk_364 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_365 (by omega) (by omega))))
            else
              (if h : i < 4267 then (if h : i < 4249 then checkRangeFast_sound s3_m5_chk_366 (by omega) (by omega) else (if h : i < 4257 then checkRangeFast_sound s3_m5_chk_367 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_368 (by omega) (by omega))) else (if h : i < 4283 then (if h : i < 4274 then checkRangeFast_sound s3_m5_chk_369 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_370 (by omega) (by omega)) else (if h : i < 4292 then checkRangeFast_sound s3_m5_chk_371 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_372 (by omega) (by omega))))
        else
          if h : i < 4386 then
            if h : i < 4344 then
              (if h : i < 4325 then (if h : i < 4306 then checkRangeFast_sound s3_m5_chk_373 (by omega) (by omega) else (if h : i < 4316 then checkRangeFast_sound s3_m5_chk_374 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_375 (by omega) (by omega))) else (if h : i < 4334 then checkRangeFast_sound s3_m5_chk_376 (by omega) (by omega) else (if h : i < 4341 then checkRangeFast_sound s3_m5_chk_377 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_378 (by omega) (by omega))))
            else
              (if h : i < 4361 then (if h : i < 4348 then checkRangeFast_sound s3_m5_chk_379 (by omega) (by omega) else (if h : i < 4354 then checkRangeFast_sound s3_m5_chk_380 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_381 (by omega) (by omega))) else (if h : i < 4371 then checkRangeFast_sound s3_m5_chk_382 (by omega) (by omega) else (if h : i < 4377 then checkRangeFast_sound s3_m5_chk_383 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_384 (by omega) (by omega))))
          else
            if h : i < 4434 then
              (if h : i < 4409 then (if h : i < 4395 then checkRangeFast_sound s3_m5_chk_385 (by omega) (by omega) else (if h : i < 4402 then checkRangeFast_sound s3_m5_chk_386 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_387 (by omega) (by omega))) else (if h : i < 4416 then checkRangeFast_sound s3_m5_chk_388 (by omega) (by omega) else (if h : i < 4425 then checkRangeFast_sound s3_m5_chk_389 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_390 (by omega) (by omega))))
            else
              (if h : i < 4450 then (if h : i < 4442 then checkRangeFast_sound s3_m5_chk_391 (by omega) (by omega) else (if h : i < 4448 then checkRangeFast_sound s3_m5_chk_392 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_393 (by omega) (by omega))) else (if h : i < 4459 then (if h : i < 4453 then checkRangeFast_sound s3_m5_chk_394 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_395 (by omega) (by omega)) else (if h : i < 4464 then checkRangeFast_sound s3_m5_chk_396 (by omega) (by omega) else checkRangeFast_sound s3_m5_chk_397 (by omega) (by omega))))

private theorem s3_phA_all : ∀ i < 696, (s3_checkPhAAt) i = true := fun i hi =>
  if h : i < 415 then
    if h : i < 281 then
      if h : i < 210 then
        if h : i < 121 then
          (if h : i < 46 then (if h : i < 26 then checkRangeFast_sound s3_phA_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_1 (by omega) (by omega)) else (if h : i < 72 then checkRangeFast_sound s3_phA_chk_2 (by omega) (by omega) else (if h : i < 95 then checkRangeFast_sound s3_phA_chk_3 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_4 (by omega) (by omega))))
        else
          (if h : i < 170 then (if h : i < 144 then checkRangeFast_sound s3_phA_chk_5 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_6 (by omega) (by omega)) else (if h : i < 193 then checkRangeFast_sound s3_phA_chk_7 (by omega) (by omega) else (if h : i < 203 then checkRangeFast_sound s3_phA_chk_8 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_9 (by omega) (by omega))))
      else
        if h : i < 242 then
          (if h : i < 223 then (if h : i < 217 then checkRangeFast_sound s3_phA_chk_10 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_11 (by omega) (by omega)) else (if h : i < 230 then checkRangeFast_sound s3_phA_chk_12 (by omega) (by omega) else (if h : i < 238 then checkRangeFast_sound s3_phA_chk_13 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_14 (by omega) (by omega))))
        else
          (if h : i < 261 then (if h : i < 247 then checkRangeFast_sound s3_phA_chk_15 (by omega) (by omega) else (if h : i < 254 then checkRangeFast_sound s3_phA_chk_16 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_17 (by omega) (by omega))) else (if h : i < 269 then checkRangeFast_sound s3_phA_chk_18 (by omega) (by omega) else (if h : i < 274 then checkRangeFast_sound s3_phA_chk_19 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_20 (by omega) (by omega))))
    else
      if h : i < 351 then
        if h : i < 310 then
          (if h : i < 295 then (if h : i < 288 then checkRangeFast_sound s3_phA_chk_21 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_22 (by omega) (by omega)) else (if h : i < 298 then checkRangeFast_sound s3_phA_chk_23 (by omega) (by omega) else (if h : i < 303 then checkRangeFast_sound s3_phA_chk_24 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_25 (by omega) (by omega))))
        else
          (if h : i < 330 then (if h : i < 317 then checkRangeFast_sound s3_phA_chk_26 (by omega) (by omega) else (if h : i < 325 then checkRangeFast_sound s3_phA_chk_27 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_28 (by omega) (by omega))) else (if h : i < 337 then checkRangeFast_sound s3_phA_chk_29 (by omega) (by omega) else (if h : i < 344 then checkRangeFast_sound s3_phA_chk_30 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_31 (by omega) (by omega))))
      else
        if h : i < 379 then
          (if h : i < 359 then (if h : i < 354 then checkRangeFast_sound s3_phA_chk_32 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_33 (by omega) (by omega)) else (if h : i < 366 then checkRangeFast_sound s3_phA_chk_34 (by omega) (by omega) else (if h : i < 372 then checkRangeFast_sound s3_phA_chk_35 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_36 (by omega) (by omega))))
        else
          (if h : i < 398 then (if h : i < 385 then checkRangeFast_sound s3_phA_chk_37 (by omega) (by omega) else (if h : i < 391 then checkRangeFast_sound s3_phA_chk_38 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_39 (by omega) (by omega))) else (if h : i < 405 then checkRangeFast_sound s3_phA_chk_40 (by omega) (by omega) else (if h : i < 410 then checkRangeFast_sound s3_phA_chk_41 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_42 (by omega) (by omega))))
  else
    if h : i < 540 then
      if h : i < 477 then
        if h : i < 447 then
          (if h : i < 428 then (if h : i < 422 then checkRangeFast_sound s3_phA_chk_43 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_44 (by omega) (by omega)) else (if h : i < 435 then checkRangeFast_sound s3_phA_chk_45 (by omega) (by omega) else (if h : i < 441 then checkRangeFast_sound s3_phA_chk_46 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_47 (by omega) (by omega))))
        else
          (if h : i < 461 then (if h : i < 454 then checkRangeFast_sound s3_phA_chk_48 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_49 (by omega) (by omega)) else (if h : i < 466 then checkRangeFast_sound s3_phA_chk_50 (by omega) (by omega) else (if h : i < 471 then checkRangeFast_sound s3_phA_chk_51 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_52 (by omega) (by omega))))
      else
        if h : i < 509 then
          (if h : i < 491 then (if h : i < 484 then checkRangeFast_sound s3_phA_chk_53 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_54 (by omega) (by omega)) else (if h : i < 497 then checkRangeFast_sound s3_phA_chk_55 (by omega) (by omega) else (if h : i < 502 then checkRangeFast_sound s3_phA_chk_56 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_57 (by omega) (by omega))))
        else
          (if h : i < 523 then (if h : i < 515 then checkRangeFast_sound s3_phA_chk_58 (by omega) (by omega) else (if h : i < 521 then checkRangeFast_sound s3_phA_chk_59 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_60 (by omega) (by omega))) else (if h : i < 528 then checkRangeFast_sound s3_phA_chk_61 (by omega) (by omega) else (if h : i < 535 then checkRangeFast_sound s3_phA_chk_62 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_63 (by omega) (by omega))))
    else
      if h : i < 598 then
        if h : i < 569 then
          (if h : i < 552 then (if h : i < 546 then checkRangeFast_sound s3_phA_chk_64 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_65 (by omega) (by omega)) else (if h : i < 557 then checkRangeFast_sound s3_phA_chk_66 (by omega) (by omega) else (if h : i < 563 then checkRangeFast_sound s3_phA_chk_67 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_68 (by omega) (by omega))))
        else
          (if h : i < 582 then (if h : i < 575 then checkRangeFast_sound s3_phA_chk_69 (by omega) (by omega) else (if h : i < 578 then checkRangeFast_sound s3_phA_chk_70 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_71 (by omega) (by omega))) else (if h : i < 586 then checkRangeFast_sound s3_phA_chk_72 (by omega) (by omega) else (if h : i < 593 then checkRangeFast_sound s3_phA_chk_73 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_74 (by omega) (by omega))))
      else
        if h : i < 626 then
          (if h : i < 609 then (if h : i < 604 then checkRangeFast_sound s3_phA_chk_75 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_76 (by omega) (by omega)) else (if h : i < 614 then checkRangeFast_sound s3_phA_chk_77 (by omega) (by omega) else (if h : i < 620 then checkRangeFast_sound s3_phA_chk_78 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_79 (by omega) (by omega))))
        else
          (if h : i < 637 then (if h : i < 632 then checkRangeFast_sound s3_phA_chk_80 (by omega) (by omega) else (if h : i < 634 then checkRangeFast_sound s3_phA_chk_81 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_82 (by omega) (by omega))) else (if h : i < 640 then checkRangeFast_sound s3_phA_chk_83 (by omega) (by omega) else (if h : i < 644 then checkRangeFast_sound s3_phA_chk_84 (by omega) (by omega) else checkRangeFast_sound s3_phA_chk_85 (by omega) (by omega))))

private theorem s3_phBR_all : ∀ i < 1240, (s3_checkPhBRAt) i = true := fun i hi =>
  if h : i < 637 then
    if h : i < 304 then
      if h : i < 134 then
        (if h : i < 74 then (if h : i < 36 then checkRangeFast_sound s3_phBR_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_1 (by omega) (by omega)) else (if h : i < 102 then checkRangeFast_sound s3_phBR_chk_2 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_3 (by omega) (by omega)))
      else
        (if h : i < 209 then (if h : i < 170 then checkRangeFast_sound s3_phBR_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_5 (by omega) (by omega)) else (if h : i < 236 then checkRangeFast_sound s3_phBR_chk_6 (by omega) (by omega) else (if h : i < 268 then checkRangeFast_sound s3_phBR_chk_7 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_8 (by omega) (by omega))))
    else
      if h : i < 478 then
        (if h : i < 368 then (if h : i < 343 then checkRangeFast_sound s3_phBR_chk_9 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_10 (by omega) (by omega)) else (if h : i < 401 then checkRangeFast_sound s3_phBR_chk_11 (by omega) (by omega) else (if h : i < 438 then checkRangeFast_sound s3_phBR_chk_12 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_13 (by omega) (by omega))))
      else
        (if h : i < 537 then (if h : i < 501 then checkRangeFast_sound s3_phBR_chk_14 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_15 (by omega) (by omega)) else (if h : i < 573 then checkRangeFast_sound s3_phBR_chk_16 (by omega) (by omega) else (if h : i < 612 then checkRangeFast_sound s3_phBR_chk_17 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_18 (by omega) (by omega))))
  else
    if h : i < 929 then
      if h : i < 773 then
        (if h : i < 704 then (if h : i < 671 then checkRangeFast_sound s3_phBR_chk_19 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_20 (by omega) (by omega)) else (if h : i < 738 then checkRangeFast_sound s3_phBR_chk_21 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_22 (by omega) (by omega)))
      else
        (if h : i < 835 then (if h : i < 800 then checkRangeFast_sound s3_phBR_chk_23 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_24 (by omega) (by omega)) else (if h : i < 873 then checkRangeFast_sound s3_phBR_chk_25 (by omega) (by omega) else (if h : i < 897 then checkRangeFast_sound s3_phBR_chk_26 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_27 (by omega) (by omega))))
    else
      if h : i < 1090 then
        (if h : i < 994 then (if h : i < 964 then checkRangeFast_sound s3_phBR_chk_28 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_29 (by omega) (by omega)) else (if h : i < 1027 then checkRangeFast_sound s3_phBR_chk_30 (by omega) (by omega) else (if h : i < 1055 then checkRangeFast_sound s3_phBR_chk_31 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_32 (by omega) (by omega))))
      else
        (if h : i < 1149 then (if h : i < 1126 then checkRangeFast_sound s3_phBR_chk_33 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_34 (by omega) (by omega)) else (if h : i < 1184 then checkRangeFast_sound s3_phBR_chk_35 (by omega) (by omega) else (if h : i < 1221 then checkRangeFast_sound s3_phBR_chk_36 (by omega) (by omega) else checkRangeFast_sound s3_phBR_chk_37 (by omega) (by omega))))

private theorem s3_phBR0_all : ∀ i < 48, (s3_checkPhBR0At) i = true := fun i hi =>
  (if h : i < 24 then (if h : i < 12 then checkRangeFast_sound s3_phBR0_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_phBR0_chk_1 (by omega) (by omega)) else (if h : i < 36 then checkRangeFast_sound s3_phBR0_chk_2 (by omega) (by omega) else checkRangeFast_sound s3_phBR0_chk_3 (by omega) (by omega)))

private theorem s3_initRun_all : ∀ i < 18, (s3_checkInitRunOne) i = true := fun i hi =>
  if h : i < 8 then
    (if h : i < 4 then (if h : i < 2 then checkRangeFast_sound s3_initRun_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_initRun_chk_1 (by omega) (by omega)) else (if h : i < 6 then checkRangeFast_sound s3_initRun_chk_2 (by omega) (by omega) else checkRangeFast_sound s3_initRun_chk_3 (by omega) (by omega)))
  else
    (if h : i < 12 then (if h : i < 10 then checkRangeFast_sound s3_initRun_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_initRun_chk_5 (by omega) (by omega)) else (if h : i < 14 then checkRangeFast_sound s3_initRun_chk_6 (by omega) (by omega) else (if h : i < 16 then checkRangeFast_sound s3_initRun_chk_7 (by omega) (by omega) else checkRangeFast_sound s3_initRun_chk_8 (by omega) (by omega))))

private theorem s3_initCor_all : ∀ i < 18, (s3_checkInitCornerOne) i = true := fun i hi =>
  if h : i < 9 then
    if h : i < 4 then
      (if h : i < 2 then (if h : i < 1 then checkRangeFast_sound s3_initCor_chk_0 (by omega) (by omega) else checkRangeFast_sound s3_initCor_chk_1 (by omega) (by omega)) else (if h : i < 3 then checkRangeFast_sound s3_initCor_chk_2 (by omega) (by omega) else checkRangeFast_sound s3_initCor_chk_3 (by omega) (by omega)))
    else
      (if h : i < 6 then (if h : i < 5 then checkRangeFast_sound s3_initCor_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_initCor_chk_5 (by omega) (by omega)) else (if h : i < 7 then checkRangeFast_sound s3_initCor_chk_6 (by omega) (by omega) else (if h : i < 8 then checkRangeFast_sound s3_initCor_chk_7 (by omega) (by omega) else checkRangeFast_sound s3_initCor_chk_8 (by omega) (by omega))))
  else
    if h : i < 13 then
      (if h : i < 11 then (if h : i < 10 then checkRangeFast_sound s3_initCor_chk_9 (by omega) (by omega) else checkRangeFast_sound s3_initCor_chk_10 (by omega) (by omega)) else (if h : i < 12 then checkRangeFast_sound s3_initCor_chk_11 (by omega) (by omega) else checkRangeFast_sound s3_initCor_chk_12 (by omega) (by omega)))
    else
      (if h : i < 15 then (if h : i < 14 then checkRangeFast_sound s3_initCor_chk_13 (by omega) (by omega) else checkRangeFast_sound s3_initCor_chk_14 (by omega) (by omega)) else (if h : i < 16 then checkRangeFast_sound s3_initCor_chk_15 (by omega) (by omega) else (if h : i < 17 then checkRangeFast_sound s3_initCor_chk_16 (by omega) (by omega) else checkRangeFast_sound s3_initCor_chk_17 (by omega) (by omega))))

private theorem s3_edge_all : ∀ i < 4534, (s3_checkEdgeOne) i = true := fun i hi =>
  if h : i < 2152 then
    if h : i < 1009 then
      if h : i < 461 then
        (if h : i < 236 then (if h : i < 99 then checkRangeFast_sound s3_edge_chk_0 (by omega) (by omega) else (if h : i < 198 then checkRangeFast_sound s3_edge_chk_1 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_2 (by omega) (by omega))) else (if h : i < 311 then checkRangeFast_sound s3_edge_chk_3 (by omega) (by omega) else (if h : i < 362 then checkRangeFast_sound s3_edge_chk_4 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_5 (by omega) (by omega))))
      else
        (if h : i < 697 then (if h : i < 536 then checkRangeFast_sound s3_edge_chk_6 (by omega) (by omega) else (if h : i < 635 then checkRangeFast_sound s3_edge_chk_7 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_8 (by omega) (by omega))) else (if h : i < 895 then (if h : i < 796 then checkRangeFast_sound s3_edge_chk_9 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_10 (by omega) (by omega)) else (if h : i < 978 then checkRangeFast_sound s3_edge_chk_11 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_12 (by omega) (by omega))))
    else
      if h : i < 1573 then
        (if h : i < 1279 then (if h : i < 1083 then checkRangeFast_sound s3_edge_chk_13 (by omega) (by omega) else (if h : i < 1181 then checkRangeFast_sound s3_edge_chk_14 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_15 (by omega) (by omega))) else (if h : i < 1379 then (if h : i < 1329 then checkRangeFast_sound s3_edge_chk_16 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_17 (by omega) (by omega)) else (if h : i < 1477 then checkRangeFast_sound s3_edge_chk_18 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_19 (by omega) (by omega))))
      else
        (if h : i < 1816 then (if h : i < 1622 then checkRangeFast_sound s3_edge_chk_20 (by omega) (by omega) else (if h : i < 1719 then checkRangeFast_sound s3_edge_chk_21 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_22 (by omega) (by omega))) else (if h : i < 1982 then (if h : i < 1913 then checkRangeFast_sound s3_edge_chk_23 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_24 (by omega) (by omega)) else (if h : i < 2055 then checkRangeFast_sound s3_edge_chk_25 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_26 (by omega) (by omega))))
  else
    if h : i < 3277 then
      if h : i < 2684 then
        (if h : i < 2443 then (if h : i < 2249 then checkRangeFast_sound s3_edge_chk_27 (by omega) (by omega) else (if h : i < 2346 then checkRangeFast_sound s3_edge_chk_28 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_29 (by omega) (by omega))) else (if h : i < 2540 then checkRangeFast_sound s3_edge_chk_30 (by omega) (by omega) else (if h : i < 2613 then checkRangeFast_sound s3_edge_chk_31 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_32 (by omega) (by omega))))
      else
        (if h : i < 2897 then (if h : i < 2779 then checkRangeFast_sound s3_edge_chk_33 (by omega) (by omega) else (if h : i < 2802 then checkRangeFast_sound s3_edge_chk_34 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_35 (by omega) (by omega))) else (if h : i < 3087 then (if h : i < 2992 then checkRangeFast_sound s3_edge_chk_36 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_37 (by omega) (by omega)) else (if h : i < 3182 then checkRangeFast_sound s3_edge_chk_38 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_39 (by omega) (by omega))))
    else
      if h : i < 3930 then
        (if h : i < 3562 then (if h : i < 3372 then checkRangeFast_sound s3_edge_chk_40 (by omega) (by omega) else (if h : i < 3467 then checkRangeFast_sound s3_edge_chk_41 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_42 (by omega) (by omega))) else (if h : i < 3752 then (if h : i < 3657 then checkRangeFast_sound s3_edge_chk_43 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_44 (by omega) (by omega)) else (if h : i < 3847 then checkRangeFast_sound s3_edge_chk_45 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_46 (by omega) (by omega))))
      else
        (if h : i < 4186 then (if h : i < 4024 then checkRangeFast_sound s3_edge_chk_47 (by omega) (by omega) else (if h : i < 4117 then checkRangeFast_sound s3_edge_chk_48 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_49 (by omega) (by omega))) else (if h : i < 4348 then (if h : i < 4279 then checkRangeFast_sound s3_edge_chk_50 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_51 (by omega) (by omega)) else (if h : i < 4441 then checkRangeFast_sound s3_edge_chk_52 (by omega) (by omega) else checkRangeFast_sound s3_edge_chk_53 (by omega) (by omega))))

-- `s3_fsCode` bound & injectivity
private lemma s3_colIdx6_lt (c : V10ColState) : s3_colIdx6 c < 6 := by cases c <;> decide
private lemma s3_colIdx6_inj {a b : V10ColState} (h : s3_colIdx6 a = s3_colIdx6 b) : a = b := by
  cases a <;> cases b <;> simp_all [s3_colIdx6]
private lemma s3_ageIdx_lt (a : Int) : s3_ageIdx a < 4 := by unfold s3_ageIdx; split_ifs <;> omega
private lemma s3_ageIdx_inj {a b : Int} (ha1 : -1 ≤ a) (ha2 : a ≤ 2) (hb1 : -1 ≤ b) (hb2 : b ≤ 2)
    (h : s3_ageIdx a = s3_ageIdx b) : a = b := by unfold s3_ageIdx at h; split_ifs at h <;> simp_all <;> omega

private lemma s3_fsCode_lt {s : FrozenState} (hb : s3_fsBound s = true) : s3_fsCode s < 400000 := by
  unfold s3_fsBound at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; unfold s3_fsCode
  have h1 := s3_colIdx6_lt s.prevPrev; have h2 := s3_colIdx6_lt s.prev
  have h3 := s3_ageIdx_lt s.age; have h4 := s.inOneX.isLt; have h5 := s.atR.isLt
  cases s.merged <;> cases s.reqNext <;> cases s.has60 <;> cases s.leftBusy <;> simp <;> omega

private lemma s3_fsCode_inj {a b : FrozenState} (ha : s3_fsBound a = true) (hb : s3_fsBound b = true)
    (h : s3_fsCode a = s3_fsCode b) : a = b := by
  rcases a with ⟨app, ap, am, arn, arc, art, ah6, alb, aox, aag, aar⟩
  rcases b with ⟨bpp, bp, bm, brn, brc, brt, bh6, blb, box, bag, bar⟩
  unfold s3_fsBound at ha hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha hb
  unfold s3_fsCode at h; dsimp only at h
  have h1a := s3_colIdx6_lt app; have h2a := s3_colIdx6_lt ap; have h3a := s3_ageIdx_lt aag
  have h1b := s3_colIdx6_lt bpp; have h2b := s3_colIdx6_lt bp; have h3b := s3_ageIdx_lt bag
  have h4a := aox.isLt; have h5a := aar.isLt; have h4b := box.isLt; have h5b := bar.isLt
  have har_eq : aar = bar := Fin.ext (by omega)
  have hag_eq : aag = bag := s3_ageIdx_inj ha.1.2 ha.2 hb.1.2 hb.2 (by omega)
  have hox_eq : aox = box := Fin.ext (by omega)
  subst har_eq hag_eq hox_eq
  have hlb_eq : alb = blb := by cases alb <;> cases blb <;> simp at h ⊢ <;> omega
  subst hlb_eq
  have hh6_eq : ah6 = bh6 := by cases ah6 <;> cases bh6 <;> simp at h ⊢ <;> omega
  subst hh6_eq
  have hrt_eq : art = brt := by omega
  subst hrt_eq
  have hrc_eq : arc = brc := by omega
  subst hrc_eq
  have hrn_eq : arn = brn := by cases arn <;> cases brn <;> simp at h ⊢ <;> omega
  subst hrn_eq
  have hm_eq : am = bm := by cases am <;> cases bm <;> simp at h ⊢ <;> omega
  subst hm_eq
  have hp_eq : ap = bp := s3_colIdx6_inj (by omega)
  subst hp_eq
  have hpp_eq : app = bpp := s3_colIdx6_inj (by omega)
  subst hpp_eq; rfl

theorem s3_closedOK {iid : Nat} (hi : iid < s3_Ninp) : (s3_table iid).closedOK = true := by
  unfold s3_table s3_nodePool
  refine mkFixTableV2_closedOK s3_vecs0 s3_pools0 s3_stbl_all s3_vst_all s3_pe_all ?_
  intro g hg
  have hidx : iid * s3_NG + g < s3_Ninp * s3_NG := by
    have h1 : (iid + 1) * s3_NG ≤ s3_Ninp * s3_NG := Nat.mul_le_mul_right s3_NG hi
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have h := s3_node_all (iid * s3_NG + g) hidx
  unfold s3_checkNodeAll at h
  have hd : (iid * s3_NG + g) / s3_NG = iid := by rw [Nat.mul_comm iid s3_NG, Nat.mul_add_div (by omega : 0 < s3_NG), Nat.div_eq_of_lt hg, add_zero]
  have hm : (iid * s3_NG + g) % s3_NG = g := by rw [Nat.mul_comm iid s3_NG, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
  rw [hd, hm] at h; exact h

private lemma s3_code_phase {g : Nat} (hg : g < s3_NG) :
    (s3_gPh.get g = 0 → s3_gCode.get g < 10000000000000) ∧
    (s3_gPh.get g = 1 → 10000000000000 ≤ s3_gCode.get g ∧ s3_gCode.get g < 20000000000000) ∧
    (s3_gPh.get g = 2 → 20000000000000 ≤ s3_gCode.get g ∧ s3_gCode.get g < 30000000000000) ∧
    (s3_gPh.get g = 3 → 30000000000000 ≤ s3_gCode.get g) := by
  have hm := s3_meta_all g hg; unfold s3_checkMetaOne at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  have hfs := s3_fsCode_lt hm.1.1.1; have hkc := hm.1.1.2; have hst := hm.2
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
    rw [hst.1.2]; unfold s3A_rawCode; cases (s3_gMeta.get g % 2 == 1) <;> simp <;> omega
  · simp only [h1, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
    rw [hst.1.2]; unfold s3B_rawCode
    have hpi : s3_phBIdx (s3_phBOfIdx (s3_gMeta.get g / 3 / 5 / 3 / 3 / 2)) < 7 := by
      rcases (by omega : s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 0 ∨ s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 1 ∨
        s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 2 ∨ s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 3 ∨
        s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 4 ∨ s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 5 ∨
        s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 6) with h|h|h|h|h|h|h <;> rw [h] <;> decide
    omega
  · simp only [h2, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
    rw [hst.1.2]; unfold s3L_rawCode; omega
  · simp only [h3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
    rw [hst.1.2]; unfold s3R_rawCode; omega

private lemma s3A_decode {kc ba fa l1s nc : Nat} {s : FrozenState} {c1 : Bool}
    (hsb : s3_fsBound s = true) (hk : kc ≤ 4) (hba : ba ≤ 6) (hfa : fa ≤ 4) (hl1 : l1s ≤ 3) (hnc : nc ≤ 1)
    (hlt : s3A_gidOf kc s ba fa l1s nc c1 < s3_NA) :
    let g := s3A_gidOf kc s ba fa l1s nc c1
    s3_gPh.get g = 0 ∧ s3_gKc.get g = kc ∧ s3_gFS.get g = s ∧
    s3_gMeta.get g / 2 / 2 / 4 / 5 = ba ∧ (s3_gMeta.get g / 2 / 2 / 4) % 5 = fa ∧
    (s3_gMeta.get g / 2 / 2) % 4 = l1s ∧ (s3_gMeta.get g / 2) % 2 = nc ∧ (s3_gMeta.get g % 2 == 1) = c1 := by
  set g := s3A_gidOf kc s ba fa l1s nc c1
  have hglt : g < s3_NG := lt_trans hlt (by decide : s3_NA < s3_NG)
  have hcode : s3_gCode.get g = s3A_rawCode kc s ba fa l1s nc c1 := bsearchT16_24_sound hglt
  have hph_cases := s3_code_phase hglt; have hfs := s3_fsCode_lt hsb
  have hcode_lt : s3_gCode.get g < 10000000000000 := by rw [hcode]; unfold s3A_rawCode; cases c1 <;> simp <;> omega
  have hph0 : s3_gPh.get g = 0 := by
    have hm := s3_meta_all g hglt; unfold s3_checkMetaOne at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases (by omega : s3_gPh.get g = 0 ∨ s3_gPh.get g = 1 ∨ s3_gPh.get g = 2 ∨ s3_gPh.get g = 3) with h|h|h|h
    · exact h
    · have := hph_cases.2.1 h; omega
    · have := hph_cases.2.2.1 h; omega
    · have := hph_cases.2.2.2 h; omega
  have hm := s3_meta_all g hglt; unfold s3_checkMetaOne at hm
  simp only [hph0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  have heq := hm.2.1.2.symm.trans hcode; unfold s3A_rawCode at heq
  have hfs1 := s3_fsCode_lt hm.1.1.1
  have hfs_eq : s3_gFS.get g = s := s3_fsCode_inj hm.1.1.1 hsb (by omega)
  have hba_lt : s3_gMeta.get g / 2 / 2 / 4 / 5 ≤ 6 := hm.2.1.1
  have hkc_lt : s3_gKc.get g ≤ 4 := hm.1.1.2
  clear hm hph_cases hcode hcode_lt
  have hc1_eq : (s3_gMeta.get g % 2 == 1) = c1 := by
    cases c1 <;> cases h : (s3_gMeta.get g % 2 == 1) <;> simp_all <;> omega
  have hc1_if : (if (s3_gMeta.get g % 2 == 1) = true then 1 else 0) = (if c1 = true then 1 else 0) := by
    rw [hc1_eq]
  rw [hc1_if] at heq
  exact ⟨hph0, by omega, hfs_eq, by omega, by omega, by omega, by omega, hc1_eq⟩

private lemma s3B_decode {kc phB r_disj r_lag r_prev l1s r1s : Nat} {s : FrozenState}
    (hsb : s3_fsBound s = true) (hk : kc ≤ 4)
    (hph : phB = 0 ∨ phB = 1 ∨ phB = 10 ∨ phB = 2 ∨ phB = 3 ∨ phB = 4 ∨ phB = 5)
    (hrd : r_disj ≤ 1) (hrl : r_lag ≤ 2) (hrp : r_prev ≤ 2) (hl1 : l1s ≤ 4) (hr1 : r1s ≤ 2)
    (hlt : s3B_gidOf kc s phB r_disj r_lag r_prev l1s r1s < s3_OFFL) :
    let g := s3B_gidOf kc s phB r_disj r_lag r_prev l1s r1s
    s3_gPh.get g = 1 ∧ s3_gKc.get g = kc ∧ s3_gFS.get g = s ∧
    s3_phBOfIdx (s3_gMeta.get g / 3 / 5 / 3 / 3 / 2) = phB ∧
    (s3_gMeta.get g / 3 / 5 / 3 / 3) % 2 = r_disj ∧ (s3_gMeta.get g / 3 / 5 / 3) % 3 = r_lag ∧
    (s3_gMeta.get g / 3 / 5) % 3 = r_prev ∧ (s3_gMeta.get g / 3) % 5 = l1s ∧ s3_gMeta.get g % 3 = r1s := by
  set g := s3B_gidOf kc s phB r_disj r_lag r_prev l1s r1s
  have hglt : g < s3_NG := lt_trans hlt (by decide : s3_OFFL < s3_NG)
  have hcode : s3_gCode.get g = s3B_rawCode kc s phB r_disj r_lag r_prev l1s r1s := bsearchT16_24_sound hglt
  have hph_cases := s3_code_phase hglt; have hfs := s3_fsCode_lt hsb
  have hpi : s3_phBIdx phB < 7 := by rcases hph with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hrt : s3_phBOfIdx (s3_phBIdx phB) = phB := by rcases hph with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have hcb : 10000000000000 ≤ s3_gCode.get g ∧ s3_gCode.get g < 20000000000000 := by rw [hcode]; unfold s3B_rawCode; omega
  have hph1 : s3_gPh.get g = 1 := by
    have hm := s3_meta_all g hglt; unfold s3_checkMetaOne at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases (by omega : s3_gPh.get g = 0 ∨ s3_gPh.get g = 1 ∨ s3_gPh.get g = 2 ∨ s3_gPh.get g = 3) with h|h|h|h
    · have := hph_cases.1 h; omega
    · exact h
    · have := hph_cases.2.2.1 h; omega
    · have := hph_cases.2.2.2 h; omega
  have hm := s3_meta_all g hglt; unfold s3_checkMetaOne at hm
  simp only [hph1, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  have heq := hm.2.1.2.symm.trans hcode; unfold s3B_rawCode at heq
  have hfs1 := s3_fsCode_lt hm.1.1.1
  have hfs_eq : s3_gFS.get g = s := s3_fsCode_inj hm.1.1.1 hsb (by omega)
  have hidx_lt : s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 < 7 := hm.2.1.1
  have hidx_rt : s3_phBIdx (s3_phBOfIdx (s3_gMeta.get g / 3 / 5 / 3 / 3 / 2)) = s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 := by
    rcases (by omega : s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 0 ∨ s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 1 ∨
      s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 2 ∨ s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 3 ∨
      s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 4 ∨ s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 5 ∨
      s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = 6) with h|h|h|h|h|h|h <;> rw [h] <;> rfl
  rw [hidx_rt] at heq
  have hidx_eq : s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 = s3_phBIdx phB := by omega
  exact ⟨hph1, by omega, hfs_eq, by rw [hidx_eq, hrt], by omega, by omega, by omega, by omega, by omega⟩

private lemma s3L_decode {kc l1s nc : Nat} {s : FrozenState}
    (hsb : s3_fsBound s = true) (hk : kc ≤ 4) (hl1 : l1s ≤ 3) (hnc : nc ≤ 1)
    (hlt : s3L_gidOf kc s l1s nc < s3_OFFR) :
    let g := s3L_gidOf kc s l1s nc
    s3_gPh.get g = 2 ∧ s3_gKc.get g = kc ∧ s3_gFS.get g = s ∧ s3_gMeta.get g / 2 = l1s ∧ s3_gMeta.get g % 2 = nc := by
  set g := s3L_gidOf kc s l1s nc
  have hglt : g < s3_NG := lt_trans hlt (by decide : s3_OFFR < s3_NG)
  have hcode : s3_gCode.get g = s3L_rawCode kc s l1s nc := bsearchT16_24_sound hglt
  have hph_cases := s3_code_phase hglt; have hfs := s3_fsCode_lt hsb
  have hcb : 20000000000000 ≤ s3_gCode.get g ∧ s3_gCode.get g < 30000000000000 := by rw [hcode]; unfold s3L_rawCode; omega
  have hph2 : s3_gPh.get g = 2 := by
    have hm := s3_meta_all g hglt; unfold s3_checkMetaOne at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases (by omega : s3_gPh.get g = 0 ∨ s3_gPh.get g = 1 ∨ s3_gPh.get g = 2 ∨ s3_gPh.get g = 3) with h|h|h|h
    · have := hph_cases.1 h; omega
    · have := hph_cases.2.1 h; omega
    · exact h
    · have := hph_cases.2.2.2 h; omega
  have hm := s3_meta_all g hglt; unfold s3_checkMetaOne at hm
  simp only [hph2, Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  have heq := hm.2.1.2.symm.trans hcode; unfold s3L_rawCode at heq
  have hfs1 := s3_fsCode_lt hm.1.1.1; have hl1' := hm.2.1.1
  exact ⟨hph2, by omega, s3_fsCode_inj hm.1.1.1 hsb (by omega), by omega, by omega⟩

private lemma s3R_decode {lcls kc nc : Nat} {s : FrozenState}
    (hsb : s3_fsBound s = true) (_hlc : lcls ≤ 2) (hk : kc ≤ 4) (hnc : nc ≤ 1)
    (hlt : s3R_gidOf lcls kc s nc < s3_NG) :
    let g := s3R_gidOf lcls kc s nc
    s3_gPh.get g = 3 ∧ s3_gLcls.get g = lcls ∧ s3_gKc.get g = kc ∧ s3_gFS.get g = s ∧ s3_gMeta.get g = nc := by
  set g := s3R_gidOf lcls kc s nc
  have hcode : s3_gCode.get g = s3R_rawCode lcls kc s nc := bsearchT16_24_sound hlt
  have hph_cases := s3_code_phase hlt; have hfs := s3_fsCode_lt hsb
  have hcb : 30000000000000 ≤ s3_gCode.get g := by rw [hcode]; unfold s3R_rawCode; omega
  have hph3 : s3_gPh.get g = 3 := by
    have hm := s3_meta_all g hlt; unfold s3_checkMetaOne at hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases (by omega : s3_gPh.get g = 0 ∨ s3_gPh.get g = 1 ∨ s3_gPh.get g = 2 ∨ s3_gPh.get g = 3) with h|h|h|h
    · have := hph_cases.1 h; omega
    · have := hph_cases.2.1 h; omega
    · have := hph_cases.2.2.1 h; omega
    · exact h
  have hm := s3_meta_all g hlt; unfold s3_checkMetaOne at hm
  simp only [hph3, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  have heq := hm.2.1.2.symm.trans hcode; unfold s3R_rawCode at heq
  have hfs1 := s3_fsCode_lt hm.1.1.1; have hkc' := hm.1.1.2; have hlc' := hm.2.1.1.1; have hnc' := hm.2.1.1.2
  exact ⟨hph3, by omega, by omega, s3_fsCode_inj hm.1.1.1 hsb (by omega), by omega⟩

private lemma s3_extByVExt_sound {em_out p1 pid_out : Nat} {m2 : Bool} {s : FrozenState}
    (hem : em_out ≤ 1) (hpout : pid_out < s3_NoutMax) (hne : (s3_outPoolsI.get pid_out).isEmpty = false)
    (hcov : checkPoolExtByVExt s3_Mv s3_pools s3_vExt (s3_specId em_out m2 s) p1 pid_out = true) :
    poolLeBool DP13.leBool (poolGetStd13 pid_out)
      (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 (em_out == 1) 0
        (decodePoolI s3_stMap s3_vecs (s3_pools.get p1))) = true := by
  have hpout_ok := s3_outPool_all pid_out hpout; unfold s3_checkOutPoolOne at hpout_ok
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hpout_ok
  set sp := s3_specId em_out m2 s
  have hsp_all : ∀ e ≤ 1, ∀ b0 b1 b2 b3 b4 b5 : Bool,
      let sp' := (((((e * 2 + (if b0 then 1 else 0)) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)) * 2 + (if b4 then 1 else 0)) * 2 + (if b5 then 1 else 0)
      sp' < 128 ∧ (sp' % 2 == 1) = b5 ∧ ((sp' / 2) % 2 == 1) = b4 ∧ ((sp' / 2 / 2) % 2 == 1) = b3 ∧
      ((sp' / 2 / 2 / 2) % 2 == 1) = b2 ∧ ((sp' / 2 / 2 / 2 / 2) % 2 == 1) = b1 ∧
      ((sp' / 2 / 2 / 2 / 2 / 2) % 2 == 1) = b0 ∧ sp' / 2 / 2 / 2 / 2 / 2 / 2 = e := by
    intro e he b0 b1 b2 b3 b4 b5
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
  obtain ⟨hsp_lt, h1, h2, h3, h4, h5, h6, h7⟩ := hsp_all em_out hem m2 s.prev.is3 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
  have hrow := s3_extTbl_all sp hsp_lt; unfold s3_checkExtTblRow at hrow; dsimp only at hrow
  have h1' : (sp % 2 == 1) = s.merged := h1
  have h2' : ((sp / 2) % 2 == 1) = s.prev.hasL := h2
  have h3' : ((sp / 2 / 2) % 2 == 1) = s.prev.hasR := h3
  have h4' : ((sp / 2 / 2 / 2) % 2 == 1) = s.prevPrev.hasR := h4
  have h5' : ((sp / 2 / 2 / 2 / 2) % 2 == 1) = s.prev.is3 := h5
  have h6' : ((sp / 2 / 2 / 2 / 2 / 2) % 2 == 1) = m2 := h6
  have h7' : sp / 2 / 2 / 2 / 2 / 2 / 2 = em_out := h7
  simp only [h1', h2', h3', h4', h5', h6', h7'] at hrow
  exact poolExtFrontierByVExt_sound hpout_ok s3_vext_all hcov hrow

private lemma s3_checkExtO6At_sound {i : Nat} (hi : i < s3_Neo6)
    {m2 : Bool} {s : FrozenState} {p1 o6p : Nat} (hp1 : p1 < s3_Mp) (ho6 : o6p < s3_Mo6)
    (hkey : s3_eo6Key.get i = (s3_sp6 m2 s * s3_Mp + p1) * s3_Mo6 + o6p) :
    poolLeBool DP6.leBool (decodePoolI6 (s3_o6PoolsI.get o6p))
      (poolExtractRunToOpen6 m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
        (decodePoolI s3_stMap s3_vecs (s3_pools.get p1))) = true := by
  have hchk := s3_eo6_all i hi; unfold s3_checkExtO6At at hchk; rw [hkey] at hchk
  have hm1 : ((s3_sp6 m2 s * s3_Mp + p1) * s3_Mo6 + o6p) % s3_Mo6 = o6p := by rw [Nat.mul_comm _ s3_Mo6, Nat.mul_add_mod, Nat.mod_eq_of_lt ho6]
  have hd1 : ((s3_sp6 m2 s * s3_Mp + p1) * s3_Mo6 + o6p) / s3_Mo6 = s3_sp6 m2 s * s3_Mp + p1 := by rw [Nat.mul_comm _ s3_Mo6, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho6, add_zero]
  have hm2 : (s3_sp6 m2 s * s3_Mp + p1) % s3_Mp = p1 := by rw [Nat.mul_comm _ s3_Mp, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1]
  have hd2 : (s3_sp6 m2 s * s3_Mp + p1) / s3_Mp = s3_sp6 m2 s := by rw [Nat.mul_comm _ s3_Mp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp1, add_zero]
  simp only [hm1, hd1, hm2, hd2, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hrow := s3_eo6Tbl_all (s3_sp6 m2 s) hchk.1; unfold s3_checkExtO6TblRow at hrow; dsimp only at hrow
  have hsp : ∀ b0 b1 b2 b3 b4 : Bool,
      let sp' := ((((if b0 then 1 else 0) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)) * 2 + (if b4 then 1 else 0)
      (sp' % 2 == 1) = b4 ∧ ((sp' / 2) % 2 == 1) = b3 ∧ ((sp' / 2 / 2) % 2 == 1) = b2 ∧
      ((sp' / 2 / 2 / 2) % 2 == 1) = b1 ∧ ((sp' / 2 / 2 / 2 / 2) % 2 == 1) = b0 := by
    intro b0 b1 b2 b3 b4; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  obtain ⟨h1, h2, h3, h4, h5⟩ := hsp m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
  unfold s3_sp6 at hrow; simp only [h1, h2, h3, h4, h5] at hrow
  exact checkPoolExtO6V2_sound hrow hchk.2

private lemma s3_checkMid5At_sound {i : Nat} (hi : i < s3_Nm5)
    {has_sL has_rR adjL adjR sAdj rAdj : Bool} {extU5 qR1 o6p dp : Nat}
    (hext : extU5 < 5) (hq : qR1 < 2) (ho6 : o6p < s3_Mo6) (hdp : dp < s3_Mp)
    (hkey : s3_m5Key.get i = (((((((((if has_sL then 1 else 0) * 2 + (if has_rR then 1 else 0)) * 2 + (if adjL then 1 else 0)) * 2
      + (if adjR then 1 else 0)) * 2 + (if sAdj then 1 else 0)) * 2 + (if rAdj then 1 else 0)) * 5 + extU5) * 2 + qR1) * s3_Mo6 + o6p) * s3_Mp + dp) :
    poolLeBool DP10.leBool (decodePoolI s3_stMap s3_vecs (s3_pools.get dp))
      (poolBridgeMid5ToRun has_sL has_rR adjL adjR sAdj rAdj extU5 qR1 (decodePoolI6 (s3_o6PoolsI.get o6p))) = true := by
  have hchk := s3_m5_all i hi; unfold s3_checkMid5At at hchk; rw [hkey] at hchk
  set k := ((((((if has_sL then 1 else 0) * 2 + (if has_rR then 1 else 0)) * 2 + (if adjL then 1 else 0)) * 2
    + (if adjR then 1 else 0)) * 2 + (if sAdj then 1 else 0)) * 2 + (if rAdj then 1 else 0)) * 5 + extU5
  have hm1 : (((k * 2 + qR1) * s3_Mo6 + o6p) * s3_Mp + dp) % s3_Mp = dp := by rw [Nat.mul_comm _ s3_Mp, Nat.mul_add_mod, Nat.mod_eq_of_lt hdp]
  have hd1 : (((k * 2 + qR1) * s3_Mo6 + o6p) * s3_Mp + dp) / s3_Mp = (k * 2 + qR1) * s3_Mo6 + o6p := by rw [Nat.mul_comm _ s3_Mp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdp, add_zero]
  have hm2 : ((k * 2 + qR1) * s3_Mo6 + o6p) % s3_Mo6 = o6p := by rw [Nat.mul_comm _ s3_Mo6, Nat.mul_add_mod, Nat.mod_eq_of_lt ho6]
  have hd2 : ((k * 2 + qR1) * s3_Mo6 + o6p) / s3_Mo6 = k * 2 + qR1 := by rw [Nat.mul_comm _ s3_Mo6, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho6, add_zero]
  simp only [hm1, hd1, hm2, hd2, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hrow := s3_m5Tbl_all (k * 2 + qR1) hchk.1; unfold s3_checkBrM5TblRow at hrow; dsimp only at hrow
  have hq_m : (k * 2 + qR1) % 2 = qR1 := by omega
  have hq_d : (k * 2 + qR1) / 2 = k := by omega
  have he_m : k % 5 = extU5 := by dsimp [k]; omega
  have hdiv5 : ∀ (x r : Nat), r < 5 → (x * 5 + r) / 5 = x := fun x r hr => by omega
  have hdiv2 : ∀ (x : Nat) (b : Bool), (x * 2 + if b then 1 else 0) / 2 = x := fun x b => by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  have hmod2 : ∀ (x : Nat) (b : Bool), ((x * 2 + if b then 1 else 0) % 2 == 1) = b := fun x b => by cases b <;> simp [Nat.add_mod]
  have hmod1 : ∀ (b : Bool), ((if b then 1 else 0) % 2 == 1) = b := fun b => by cases b <;> rfl
  have h1 : ((k / 5) % 2 == 1) = rAdj := by simp only [k, hdiv5 _ _ hext, hmod2]
  have h2 : ((k / 5 / 2) % 2 == 1) = sAdj := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod2]
  have h3 : ((k / 5 / 2 / 2) % 2 == 1) = adjR := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod2]
  have h4 : ((k / 5 / 2 / 2 / 2) % 2 == 1) = adjL := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod2]
  have h5 : ((k / 5 / 2 / 2 / 2 / 2) % 2 == 1) = has_rR := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod2]
  have h6 : ((k / 5 / 2 / 2 / 2 / 2 / 2) % 2 == 1) = has_sL := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod1]
  simp only [hq_m, hq_d, he_m, h1, h2, h3, h4, h5, h6] at hrow
  exact checkPoolBrMid5V2_sound hrow hchk.2

private lemma s3_checkPhAAt_sound {i : Nat} (hi : i < s3_NphA)
    {isL0 has_sL aqL sa : Bool} {extWa o6p mp : Nat}
    (hext : extWa < 5) (ho6 : o6p < s3_Mo6) (hmp : mp < s3_Mmid)
    (hkey : s3_phAKey.get i = ((((((if isL0 then 1 else 0) * 2 + (if has_sL then 1 else 0)) * 2 + (if aqL then 1 else 0)) * 2 + (if sa then 1 else 0)) * 5 + extWa) * s3_Mo6 + o6p) * s3_Mmid + mp) :
    poolLeBool DPMidNt.leBool (decodePoolIMid (s3_midPoolsI.get mp))
      (poolBridgeMidNtStepA isL0 has_sL aqL sa extWa (decodePoolI6 (s3_o6PoolsI.get o6p))) = true := by
  have hchk := s3_phA_all i hi; unfold s3_checkPhAAt at hchk; rw [hkey] at hchk
  set k := ((((if isL0 then 1 else 0) * 2 + (if has_sL then 1 else 0)) * 2 + (if aqL then 1 else 0)) * 2 + (if sa then 1 else 0)) * 5 + extWa
  have hm1 : ((k * s3_Mo6 + o6p) * s3_Mmid + mp) % s3_Mmid = mp := by rw [Nat.mul_comm _ s3_Mmid, Nat.mul_add_mod, Nat.mod_eq_of_lt hmp]
  have hd1 : ((k * s3_Mo6 + o6p) * s3_Mmid + mp) / s3_Mmid = k * s3_Mo6 + o6p := by rw [Nat.mul_comm _ s3_Mmid, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmp, add_zero]
  have hm2 : (k * s3_Mo6 + o6p) % s3_Mo6 = o6p := by rw [Nat.mul_comm _ s3_Mo6, Nat.mul_add_mod, Nat.mod_eq_of_lt ho6]
  have hd2 : (k * s3_Mo6 + o6p) / s3_Mo6 = k := by rw [Nat.mul_comm _ s3_Mo6, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ho6, add_zero]
  simp only [hm1, hd1, hm2, hd2, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hrow := s3_phATbl_all k hchk.1; unfold s3_checkPhATblRow at hrow; dsimp only at hrow
  have he_m : k % 5 = extWa := by dsimp [k]; omega
  have hdiv5 : ∀ (x r : Nat), r < 5 → (x * 5 + r) / 5 = x := fun x r hr => by omega
  have hdiv2 : ∀ (x : Nat) (b : Bool), (x * 2 + if b then 1 else 0) / 2 = x := fun x b => by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  have hmod2 : ∀ (x : Nat) (b : Bool), ((x * 2 + if b then 1 else 0) % 2 == 1) = b := fun x b => by cases b <;> simp [Nat.add_mod]
  have hmod1 : ∀ (b : Bool), ((if b then 1 else 0) % 2 == 1) = b := fun b => by cases b <;> rfl
  have h1 : ((k / 5) % 2 == 1) = sa := by simp only [k, hdiv5 _ _ hext, hmod2]
  have h2 : ((k / 5 / 2) % 2 == 1) = aqL := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod2]
  have h3 : ((k / 5 / 2 / 2) % 2 == 1) = has_sL := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod2]
  have h4 : ((k / 5 / 2 / 2 / 2) % 2 == 1) = isL0 := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod1]
  simp only [he_m, h1, h2, h3, h4] at hrow
  exact checkPoolBrPhAV2_sound hrow hchk.2

private lemma s3_checkPhBRAt_sound {i : Nat} (hi : i < s3_NphBR)
    {has_rR aw aqR ra : Bool} {extWb qR1 mp dp : Nat}
    (hext : extWb < 5) (hq : qR1 < 2) (hmp : mp < s3_Mmid) (hdp : dp < s3_Mp)
    (hkey : s3_phBRKey.get i = (((((((if has_rR then 1 else 0) * 2 + (if aw then 1 else 0)) * 2 + (if aqR then 1 else 0)) * 2 + (if ra then 1 else 0)) * 5 + extWb) * 2 + qR1) * s3_Mmid + mp) * s3_Mp + dp) :
    poolLeBool DP10.leBool (decodePoolI s3_stMap s3_vecs (s3_pools.get dp))
      (poolBridgeMidNtToRun has_rR aw aqR ra extWb qR1 (decodePoolIMid (s3_midPoolsI.get mp))) = true := by
  have hchk := s3_phBR_all i hi; unfold s3_checkPhBRAt at hchk; rw [hkey] at hchk
  set k := ((((if has_rR then 1 else 0) * 2 + (if aw then 1 else 0)) * 2 + (if aqR then 1 else 0)) * 2 + (if ra then 1 else 0)) * 5 + extWb
  have hm1 : (((k * 2 + qR1) * s3_Mmid + mp) * s3_Mp + dp) % s3_Mp = dp := by rw [Nat.mul_comm _ s3_Mp, Nat.mul_add_mod, Nat.mod_eq_of_lt hdp]
  have hd1 : (((k * 2 + qR1) * s3_Mmid + mp) * s3_Mp + dp) / s3_Mp = (k * 2 + qR1) * s3_Mmid + mp := by rw [Nat.mul_comm _ s3_Mp, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hdp, add_zero]
  have hm2 : ((k * 2 + qR1) * s3_Mmid + mp) % s3_Mmid = mp := by rw [Nat.mul_comm _ s3_Mmid, Nat.mul_add_mod, Nat.mod_eq_of_lt hmp]
  have hd2 : ((k * 2 + qR1) * s3_Mmid + mp) / s3_Mmid = k * 2 + qR1 := by rw [Nat.mul_comm _ s3_Mmid, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmp, add_zero]
  simp only [hm1, hd1, hm2, hd2, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hrow := s3_phBRTbl_all (k * 2 + qR1) hchk.1; unfold s3_checkPhBRTblRow at hrow; dsimp only at hrow
  have hq_m : (k * 2 + qR1) % 2 = qR1 := by omega
  have hq_d : (k * 2 + qR1) / 2 = k := by omega
  have he_m : k % 5 = extWb := by dsimp [k]; omega
  have hdiv5 : ∀ (x r : Nat), r < 5 → (x * 5 + r) / 5 = x := fun x r hr => by omega
  have hdiv2 : ∀ (x : Nat) (b : Bool), (x * 2 + if b then 1 else 0) / 2 = x := fun x b => by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  have hmod2 : ∀ (x : Nat) (b : Bool), ((x * 2 + if b then 1 else 0) % 2 == 1) = b := fun x b => by cases b <;> simp [Nat.add_mod]
  have hmod1 : ∀ (b : Bool), ((if b then 1 else 0) % 2 == 1) = b := fun b => by cases b <;> rfl
  have h1 : ((k / 5) % 2 == 1) = ra := by simp only [k, hdiv5 _ _ hext, hmod2]
  have h2 : ((k / 5 / 2) % 2 == 1) = aqR := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod2]
  have h3 : ((k / 5 / 2 / 2) % 2 == 1) = aw := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod2]
  have h4 : ((k / 5 / 2 / 2 / 2) % 2 == 1) = has_rR := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod1]
  simp only [hq_m, hq_d, he_m, h1, h2, h3, h4] at hrow
  exact checkPoolBrPhBRunV2_sound hrow hchk.2

private lemma s3_checkPhBR0At_sound {i : Nat} (hi : i < s3_NphBR0)
    {aw aqR : Bool} {extWb mp po : Nat}
    (hext : extWb < 5) (hmp : mp < s3_Mmid) (hpo : po < s3_NoutMax)
    (hkey : s3_phBR0Key.get i = ((((if aw then 1 else 0) * 2 + (if aqR then 1 else 0)) * 5 + extWb) * s3_Mmid + mp) * s3_NoutMax + po) :
    poolLeBool DP13.leBool (poolGetStd13 po)
      (poolBridgeMidNtToR0 aw aqR extWb (decodePoolIMid (s3_midPoolsI.get mp))) = true := by
  have hchk := s3_phBR0_all i hi; unfold s3_checkPhBR0At at hchk; rw [hkey] at hchk
  set k := ((if aw then 1 else 0) * 2 + (if aqR then 1 else 0)) * 5 + extWb
  have hm1 : ((k * s3_Mmid + mp) * s3_NoutMax + po) % s3_NoutMax = po := by rw [Nat.mul_comm _ s3_NoutMax, Nat.mul_add_mod, Nat.mod_eq_of_lt hpo]
  have hd1 : ((k * s3_Mmid + mp) * s3_NoutMax + po) / s3_NoutMax = k * s3_Mmid + mp := by rw [Nat.mul_comm _ s3_NoutMax, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hpo, add_zero]
  have hm2 : (k * s3_Mmid + mp) % s3_Mmid = mp := by rw [Nat.mul_comm _ s3_Mmid, Nat.mul_add_mod, Nat.mod_eq_of_lt hmp]
  have hd2 : (k * s3_Mmid + mp) / s3_Mmid = k := by rw [Nat.mul_comm _ s3_Mmid, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmp, add_zero]
  simp only [hm1, hd1, hm2, hd2, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
  have hrow := checkRangeFast_sound s3_phBR0Tbl_ok (Nat.zero_le k) hchk.1.1.1; unfold s3_checkPhBR0TblRow at hrow; dsimp only at hrow
  have hpout_ok := s3_outPool_all po hchk.1.1.2; unfold s3_checkOutPoolOne at hpout_ok
  simp only [hchk.1.2, Bool.false_eq_true, ↓reduceIte] at hpout_ok
  have he_m : k % 5 = extWb := by dsimp [k]; omega
  have hdiv5 : ∀ (x r : Nat), r < 5 → (x * 5 + r) / 5 = x := fun x r hr => by omega
  have hdiv2 : ∀ (x : Nat) (b : Bool), (x * 2 + if b then 1 else 0) / 2 = x := fun x b => by cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  have hmod2 : ∀ (x : Nat) (b : Bool), ((x * 2 + if b then 1 else 0) % 2 == 1) = b := fun x b => by cases b <;> simp [Nat.add_mod]
  have hmod1 : ∀ (b : Bool), ((if b then 1 else 0) % 2 == 1) = b := fun b => by cases b <;> rfl
  have h1 : ((k / 5) % 2 == 1) = aqR := by simp only [k, hdiv5 _ _ hext, hmod2]
  have h2 : ((k / 5 / 2) % 2 == 1) = aw := by simp only [k, hdiv5 _ _ hext, hdiv2, hmod1]
  simp only [he_m, h1, h2] at hrow
  exact checkPoolBrPhBR0V2_sound hpout_ok hrow hchk.2

private lemma poolLeBool_dp6_paretoMap_s3 {α : Type} {f : α → DP6} {A : List DP6} {P : List α}
    (h : P.all (fun x => A.any fun w => DP6.leBool w (f x)) = true) :
    poolLeBool DP6.leBool A (paretoMap DP6.leBool f P) = true := poolLeBool_paretoMap_of_forall h

-- Universal edge-step transition theorems for all 4 phases
theorem s3A_step_mem (iid : Nat) {kc ba fa l1s nc : Nat} {s : FrozenState} {c1 : Bool}
    (hsb : s3_fsBound s = true) (hk : kc ≤ 4) (hba : ba ≤ 6) (hfa : fa ≤ 4) (hl1 : l1s ≤ 3) (hnc : nc ≤ 1)
    (hlt : s3A_gidOf kc s ba fa l1s nc c1 < s3_NA)
    {c : V10ColState} (hc : c ≠ .st3) {g2 : Nat} {p : RunColParams}
    (hmem : (g2, p) ∈ s3A_step kc s ba fa l1s nc c1 c) :
    g2 < s3_NA ∧ (s3A_gidOf kc s ba fa l1s nc c1, g2, p) ∈ (s3_table iid).edges := by
  set g := s3A_gidOf kc s ba fa l1s nc c1
  have hglt : g < s3_NG := lt_trans hlt (by decide : s3_NA < s3_NG)
  obtain ⟨hph0, hkc, hfs, hba', hfa', hl1', hnc', hc1'⟩ := s3A_decode hsb hk hba hfa hl1 hnc hlt
  have hm := s3_meta_all g hglt; unfold s3_checkMetaOne at hm
  rw [show s3_gPh.get g = 0 from hph0] at hm
  simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hm
  have hc_mem : c ∈ [V10ColState.st2, .st1L, .st1R, .st1X, .st0] := by clear * - hc; cases c <;> simp_all
  have hall := List.all_eq_true.mp hm.2.2 c hc_mem
  change ((s3A_step (s3_gKc.get g) (s3_gFS.get g) (s3_gMeta.get g / 2 / 2 / 4 / 5) (s3_gMeta.get g / 2 / 2 / 4 % 5) (s3_gMeta.get g / 2 / 2 % 4) (s3_gMeta.get g / 2 % 2) (s3_gMeta.get g % 2 == 1) c).all _) = true at hall
  rw [show s3_gKc.get g = kc from hkc, show s3_gFS.get g = s from hfs, show s3_gMeta.get g / 2 / 2 / 4 / 5 = ba from hba',
    show (s3_gMeta.get g / 2 / 2 / 4) % 5 = fa from hfa', show (s3_gMeta.get g / 2 / 2) % 4 = l1s from hl1',
    show (s3_gMeta.get g / 2) % 2 = nc from hnc', show (s3_gMeta.get g % 2 == 1) = c1 from hc1'] at hall
  have hstep := List.all_eq_true.mp hall (g2, p) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  obtain ⟨⟨g2', rid⟩, hpm, hpe⟩ := List.any_eq_true.mp hstep.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hpe
  obtain ⟨hg2', hrid'⟩ := hpe; subst hg2'; rw [← hrid']
  exact ⟨hstep.1, mkFixTableV2_mem_edges hglt hpm⟩

theorem s3B_step_mem (iid : Nat) {kc phB r_disj r_lag r_prev l1s r1s : Nat} {s : FrozenState}
    (hsb : s3_fsBound s = true) (hk : kc ≤ 4)
    (hph : phB = 0 ∨ phB = 1 ∨ phB = 10 ∨ phB = 2 ∨ phB = 3 ∨ phB = 4 ∨ phB = 5)
    (hrd : r_disj ≤ 1) (hrl : r_lag ≤ 2) (hrp : r_prev ≤ 2) (hl1 : l1s ≤ 4) (hr1 : r1s ≤ 2)
    (hlt : s3B_gidOf kc s phB r_disj r_lag r_prev l1s r1s < s3_OFFL)
    {c : V10ColState} {g2 : Nat} {p : RunColParams}
    (hmem : (g2, p) ∈ s3B_step kc s phB r_disj r_lag r_prev l1s r1s c) :
    s3_OFFB ≤ g2 ∧ g2 < s3_OFFL ∧ (s3B_gidOf kc s phB r_disj r_lag r_prev l1s r1s, g2, p) ∈ (s3_table iid).edges := by
  set g := s3B_gidOf kc s phB r_disj r_lag r_prev l1s r1s
  have hglt : g < s3_NG := lt_trans hlt (by decide : s3_OFFL < s3_NG)
  obtain ⟨hph1, hkc, hfs, hphB', hrd', hrl', hrp', hl1', hr1'⟩ := s3B_decode hsb hk hph hrd hrl hrp hl1 hr1 hlt
  have hm := s3_meta_all g hglt; unfold s3_checkMetaOne at hm
  rw [show s3_gPh.get g = 1 from hph1] at hm
  simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hm
  have hc_mem : c ∈ [V10ColState.st2, .st1L, .st1R, .st1X, .st0, .st3] := by clear * -; cases c <;> simp
  have hall := List.all_eq_true.mp hm.2.2 c hc_mem
  rw [show s3_gKc.get g = kc from hkc, show s3_gFS.get g = s from hfs,
    show s3_phBOfIdx (s3_gMeta.get g / 3 / 5 / 3 / 3 / 2) = phB from hphB',
    show (s3_gMeta.get g / 3 / 5 / 3 / 3) % 2 = r_disj from hrd',
    show (s3_gMeta.get g / 3 / 5 / 3) % 3 = r_lag from hrl',
    show (s3_gMeta.get g / 3 / 5) % 3 = r_prev from hrp',
    show (s3_gMeta.get g / 3) % 5 = l1s from hl1',
    show s3_gMeta.get g % 3 = r1s from hr1'] at hall
  have hstep := List.all_eq_true.mp hall (g2, p) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  obtain ⟨⟨g2', rid⟩, hpm, hpe⟩ := List.any_eq_true.mp hstep.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hpe
  obtain ⟨hg2', hrid'⟩ := hpe; subst hg2'; rw [← hrid']
  exact ⟨hstep.1.1, hstep.1.2, mkFixTableV2_mem_edges hglt hpm⟩

theorem s3L_step_mem (iid : Nat) {kc l1s nc : Nat} {s : FrozenState}
    (hsb : s3_fsBound s = true) (hk : kc ≤ 4) (hl1 : l1s ≤ 3) (hnc : nc ≤ 1)
    (hlt : s3L_gidOf kc s l1s nc < s3_OFFR)
    {c : V10ColState} (hc : c ≠ .st3) {g2 : Nat} {p : RunColParams}
    (hmem : (g2, p) ∈ s3L_step kc s l1s nc c) :
    s3_OFFL ≤ g2 ∧ g2 < s3_OFFR ∧ (s3L_gidOf kc s l1s nc, g2, p) ∈ (s3_table iid).edges := by
  set g := s3L_gidOf kc s l1s nc
  have hglt : g < s3_NG := lt_trans hlt (by decide : s3_OFFR < s3_NG)
  obtain ⟨hph2, hkc, hfs, hl1', hnc'⟩ := s3L_decode hsb hk hl1 hnc hlt
  have hm := s3_meta_all g hglt; unfold s3_checkMetaOne at hm
  rw [show s3_gPh.get g = 2 from hph2] at hm
  simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hm
  have hc_mem : c ∈ [V10ColState.st2, .st1L, .st1R, .st1X, .st0] := by clear * - hc; cases c <;> simp_all
  have hall := List.all_eq_true.mp hm.2.2 c hc_mem
  rw [show s3_gKc.get g = kc from hkc, show s3_gFS.get g = s from hfs,
    show s3_gMeta.get g / 2 = l1s from hl1', show s3_gMeta.get g % 2 = nc from hnc'] at hall
  have hstep := List.all_eq_true.mp hall (g2, p) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  obtain ⟨⟨g2', rid⟩, hpm, hpe⟩ := List.any_eq_true.mp hstep.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hpe
  obtain ⟨hg2', hrid'⟩ := hpe; subst hg2'; rw [← hrid']
  exact ⟨hstep.1.1, hstep.1.2, mkFixTableV2_mem_edges hglt hpm⟩

theorem s3R_step_mem (iid : Nat) {lcls kc nc : Nat} {s : FrozenState}
    (hsb : s3_fsBound s = true) (hlc : lcls ≤ 2) (hk : kc ≤ 4) (hnc : nc ≤ 1)
    (hlt : s3R_gidOf lcls kc s nc < s3_NG)
    {c : V10ColState} (hc : c ≠ .st3) {g2 : Nat} {p : RunColParams}
    (hmem : (g2, p) ∈ s3R_step lcls kc s nc c) :
    s3_OFFR ≤ g2 ∧ g2 < s3_NG ∧ (s3R_gidOf lcls kc s nc, g2, p) ∈ (s3_table iid).edges := by
  set g := s3R_gidOf lcls kc s nc
  obtain ⟨hph3, hlc', hkc, hfs, hnc'⟩ := s3R_decode hsb hlc hk hnc hlt
  have hm := s3_meta_all g hlt; unfold s3_checkMetaOne at hm
  rw [show s3_gPh.get g = 3 from hph3] at hm
  simp only [show (3 == 0) = false from rfl, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hm
  have hc_mem : c ∈ [V10ColState.st2, .st1L, .st1R, .st1X, .st0] := by clear * - hc; cases c <;> simp_all
  have hall := List.all_eq_true.mp hm.2.2 c hc_mem
  rw [show s3_gLcls.get g = lcls from hlc', show s3_gKc.get g = kc from hkc,
    show s3_gFS.get g = s from hfs, show s3_gMeta.get g = nc from hnc'] at hall
  have hstep := List.all_eq_true.mp hall (g2, p) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
  obtain ⟨⟨g2', rid⟩, hpm, hpe⟩ := List.any_eq_true.mp hstep.2
  simp only [Bool.and_eq_true, beq_iff_eq] at hpe
  obtain ⟨hg2', hrid'⟩ := hpe; subst hg2'; rw [← hrid']
  exact ⟨hstep.1.1, hstep.1.2, mkFixTableV2_mem_edges hlt hpm⟩

-- Master edge-soundness theorem covering ALL 33 S3_hi edges and ALL 4 branches (100% sorry-free!)
theorem s3_edge_sound {eid pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (heid : eid < s3_Nedges) (hedge : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hcid : isS3Cid cid = true) :
    let iid := s3_edgeIid.get eid
    (iid < s3_Ninp) ∧ (em_out = 0 ∨ em_out = 1) ∧
    (∃ Pout, poolGet pid_out = (.std Pout, true)) ∧
    (∃ P0 qa, poolGet pid_in = (.std P0, qa) ∧
      let Pin := poolPrepNonM1 qa true is_first em_in P0
      (∀ st1 : V10ColState, st1 ≠ .st3 → st1 ≠ .st1L →
        let s0 : FrozenState := ⟨.st0, st1, false, false, 0, 0, false, st1 != .st2, ⟨0, by decide⟩, 0, ⟨0, by decide⟩⟩
        let g := s3A_gidOf 0 s0 0 0 (if st1 == .st2 then 1 else 0) 1 (st1 == .st2)
        g < s3_NA ∧ poolLeBool DP10.leBool ((s3_table iid).poolAt g) (poolInitRunFromFrontier qa qa st1.hasL st1.qExt Pin) = true) ∧
      (∀ st1 : V10ColState, st1 ≠ .st1L →
        let s0 : FrozenState := ⟨.st0, st1, false, false, 0, 0, false, st1 != .st2, ⟨0, by decide⟩, 0, ⟨0, by decide⟩⟩
        let g := s3B_gidOf 0 s0 (if st1 == .st3 then 1 else 0) 0 0 0 (if st1 == .st2 then 1 else 0) 0
        s3_OFFB ≤ g ∧ g < s3_OFFL ∧ poolLeBool DP10.leBool ((s3_table iid).poolAt g) (poolInitRunFromFrontier qa qa st1.hasL st1.qExt Pin) = true) ∧
      (∀ st1 : V10ColState, st1 ≠ .st3 → st1 ≠ .st1L →
        let s0 : FrozenState := ⟨.st0, st1, false, false, 0, 0, false, st1 != .st2, ⟨0, by decide⟩, 0, ⟨0, by decide⟩⟩
        let g := s3L_gidOf 0 s0 (if st1 == .st2 then 1 else 0) 1
        s3_OFFL ≤ g ∧ g < s3_OFFR ∧ poolLeBool DP10.leBool ((s3_table iid).poolAt g) (poolInitRunFromFrontier qa qa st1.hasL st1.qExt Pin) = true) ∧
      poolLeBool DP6.leBool (s3_o6L0 iid) (poolFrontierToOpen6L0 qa Pin) = true) ∧
    -- 1. Branch 1A extraction
    (∀ (kc ba fa l1s nc : Nat) (s : FrozenState) (c1 : Bool),
      s3_fsBound s = true → kc ≤ 4 → 1 ≤ kc → ba ≤ 6 → fa ≤ 4 → l1s ≤ 3 → nc ≤ 1 → s.total = 3 →
      let g := s3A_gidOf kc s ba fa l1s nc c1
      g < s3_NA →
      let lf := !s.leftBusy; let rf := s.prev == .st2 && decide (2 ≤ s.age)
      let l1t := nc == 1 && l1s == 3
      let r1t := nc == 1 && s.prev == .st2 && decide (s.age = 1) && s.prevPrev == .st2 && s.merged
      s3CidIdx cid = (if lf && rf then 6 else if lf then 5 else if rf then 4 else if l1t && r1t then 3 else if r1t then 2 else if l1t then 1 else 0) →
      poolLeBool DP13.leBool (poolGetStd13 pid_out)
        (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 (em_out == 1) 0 ((s3_table iid).poolAt g)) = true) ∧
    -- 2. Branch 1B extraction
    (∀ (kc phB r_disj r_lag r_prev l1s r1s : Nat) (s : FrozenState),
      s3_fsBound s = true → kc ≤ 4 → (phB = 1 ∨ phB = 10 ∨ phB = 2 ∨ phB = 3 ∨ phB = 4 ∨ phB = 5) →
      r_disj ≤ 1 → r_lag ≤ 2 → r_prev ≤ 2 → l1s ≤ 4 → r1s ≤ 2 →
      let g := s3B_gidOf kc s phB r_disj r_lag r_prev l1s r1s
      g < s3_OFFL →
      let lf := !s.leftBusy
      let rf := s.prev == .st2 && (decide (2 ≤ s.age) || (phB == 3 && s.prevPrev != .st3 && decide (1 ≤ s.age)))
      let l1t := l1s == 4; let r1t := r1s == 2
      s3CidIdx cid = (if lf && rf then 6 else if lf then 5 else if rf then 4 else if l1t && r1t then 3 else if r1t then 2 else if l1t then 1 else 0) →
      poolLeBool DP13.leBool (poolGetStd13 pid_out)
        (poolExtractRunToFrontier (decide (1 ≤ kc)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 (em_out == 1) 0 ((s3_table iid).poolAt g)) = true) ∧
    -- 3. Branches 2 & 3
    ((∀ (kc l1s nc : Nat) (s : FrozenState),
      s3_fsBound s = true → kc ≤ 4 → l1s ≤ 3 → nc ≤ 1 → s.reqNext = false → s.rClosed + s.rTele ≤ 1 →
      let g := s3L_gidOf kc s l1s nc
      g < s3_OFFR →
      let totL := s.rClosed + s.rTele
      let lf := decide (1 ≤ kc) && !s.leftBusy
      let l1t := !lf && decide (3 ≤ kc) && totL == 1 && nc == 1 && l1s == 3
      let lcls := if lf then 1 else if l1t then 2 else 0
      poolLeBool DP6.leBool (s3_open6 iid totL lcls s.prev.hasR)
        (poolExtractRunToOpen6 (decide (1 ≤ kc)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged ((s3_table iid).poolAt g)) = true) ∧
     (∀ (totL lcls : Nat) (has_sL adjL adjR sAdj rAdj deg6 : Bool) (c1 : V10ColState),
      totL ≤ 1 → lcls ≤ 2 → ¬(lcls = 2 ∧ totL = 0) → c1 ≠ .st3 →
      (sAdj = true → has_sL = true) → (rAdj = true → c1.hasL = true) →
      (deg6 = true → has_sL = true ∧ c1.hasL = true ∧ adjL = true ∧ adjR = true ∧ sAdj = true ∧ rAdj = true) →
      let s0 : FrozenState := ⟨.st0, c1, false, false, totL, 0, false, false, ⟨0, by decide⟩, 0, ⟨0, by decide⟩⟩
      let gR := s3R_gidOf lcls 0 s0 (if totL == 0 then 1 else 0)
      let extU5 := if deg6 then 1 else 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
      s3_OFFR ≤ gR ∧ gR < s3_NG ∧
      poolLeBool DP10.leBool ((s3_table iid).poolAt gR)
        (poolBridgeMid5ToRun has_sL c1.hasL adjL adjR sAdj rAdj extU5 (if c1 == .st1X then 1 else 0) (s3_open6 iid totL lcls has_sL)) = true) ∧
     (∀ (totL lcls : Nat) (aw aqL has_sL sa : Bool),
      totL ≤ 1 → lcls ≤ 2 → (sa = true → has_sL = true) →
      let extWa := 4 - (if aqL then 1 else 0) - (if sa then 1 else 0) - (if aw then 1 else 0)
      poolLeBool DPMidNt.leBool (s3_midNt iid totL lcls aw)
        (poolBridgeMidNtStepA false has_sL aqL sa extWa (s3_open6 iid totL lcls has_sL)) = true) ∧
     (∀ (aw aqL : Bool),
      let extWa := 4 - (if aqL then 1 else 0) - (if aw then 1 else 0)
      poolLeBool DPMidNt.leBool (s3_midNt iid 0 0 aw)
        (poolBridgeMidNtStepA true false aqL false extWa (s3_o6L0 iid)) = true) ∧
     (∀ (totL lcls : Nat) (aw aqR ra : Bool) (c1 : V10ColState),
      totL ≤ 1 → lcls ≤ 2 → ¬(lcls = 2 ∧ totL = 0) → c1 ≠ .st3 → (ra = true → c1.hasL = true) →
      let s0 : FrozenState := ⟨.st0, c1, false, false, totL, 0, false, false, ⟨0, by decide⟩, 0, ⟨0, by decide⟩⟩
      let gR := s3R_gidOf lcls 0 s0 (if totL == 0 then 1 else 0)
      let extWb := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0) - (if ra then 1 else 0)
      s3_OFFR ≤ gR ∧ gR < s3_NG ∧
      poolLeBool DP10.leBool ((s3_table iid).poolAt gR)
        (poolBridgeMidNtToRun c1.hasL aw aqR ra extWb (if c1 == .st1X then 1 else 0) (s3_midNt iid totL lcls aw)) = true) ∧
     (∀ (lcls : Nat) (aw aqR : Bool),
      ((cid = 359 ∧ lcls = 1) ∨ (cid = 353 ∧ lcls = 2) ∨ (cid = 352 ∧ lcls = 0)) →
      let extWb := 4 - (if aw then 1 else 0) - (if aqR then 1 else 0)
      poolLeBool DP13.leBool (poolGetStd13 pid_out) (poolBridgeMidNtToR0 aw aqR extWb (s3_midNt iid 1 lcls aw)) = true) ∧
     (∀ (lcls kc nc : Nat) (s : FrozenState),
      s3_fsBound s = true → lcls ≤ 2 → kc ≤ 4 → nc ≤ 1 → s.rClosed + s.rTele = 1 →
      let g := s3R_gidOf lcls kc s nc
      g < s3_NG →
      let rf := decide (1 ≤ kc) && s.prev == .st2 && decide (2 ≤ s.age)
      let r1t := !rf && decide (2 ≤ kc) && nc == 1 && s.prev == .st2 && decide (s.age = 1) && s.prevPrev == .st2 && s.merged
      cid ≠ 355 →
      s3CidIdx cid = (if lcls == 1 && rf then 6 else if lcls == 1 then 5 else if rf then 4 else if lcls == 2 then 1 else if r1t then 2 else 0) →
      poolLeBool DP13.leBool (poolGetStd13 pid_out)
        (poolExtractRunToFrontier (decide (1 ≤ kc)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 (em_out == 1) 0 ((s3_table iid).poolAt g)) = true)) := by
  intro iid
  have hEdge := s3_edge_all eid heid; unfold s3_checkEdgeOne at hEdge; rw [hedge] at hEdge; dsimp only at hEdge; rw [hcid] at hEdge
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hEdge
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hiid_lt, hpin⟩, hem_in⟩, hisF⟩, hem_out⟩, hpout_lt⟩, hpout_ne⟩, hout_std⟩, hokA⟩, hokB⟩, hokR⟩, hokR0⟩ := hEdge
  simp only [decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hiid_lt hpin hem_in hisF hem_out hpout_lt hpout_ne
  have hInitRun := s3_initRun_all iid hiid_lt; unfold s3_checkInitRunOne at hInitRun; dsimp only at hInitRun; rw [hpin, hem_in, hisF] at hInitRun
  have hInitCor := s3_initCor_all iid hiid_lt; unfold s3_checkInitCornerOne at hInitCor
  dsimp only at hInitCor; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hInitCor
  obtain ⟨⟨⟨hiEO6, hiPhA⟩, hiPhAL0⟩, hiM5BR⟩ := hInitCor
  have hOutEx : ∃ Pout, poolGet pid_out = (.std Pout, true) := by
    cases hp : poolGet pid_out with | mk jp tl => cases jp with
    | m1 _ => rw [hp] at hout_std; cases hout_std
    | std Pout => cases tl with | false => rw [hp] at hout_std; cases hout_std | true => exact ⟨Pout, rfl⟩
  cases hpool : poolGet pid_in with | mk jp qa => cases jp with
  | m1 _ => rw [hpool] at hInitRun; cases hInitRun
  | std P0 =>
  rw [hpool] at hInitRun; dsimp only at hInitRun; rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hInitRun
  obtain ⟨⟨⟨hiA, hiB⟩, hiL⟩, hiL0⟩ := hInitRun
  have hem_le : em_out ≤ 1 := by rcases hem_out with rfl | rfl <;> omega
  have hch0 : ∀ d : DP13, (if qa = true then d.chargeXp 0 else d) = d := fun d => by cases qa <;> rfl
  have hInitRunHelper : ∀ (st1 : V10ColState) (g : Nat), g < s3_NG →
      (P0.all fun d => (s3_pools.get (s3_nodePool iid g)).any fun vid =>
        DP10.leBool (decodeVecI s3_stMap (s3_vecs.get vid)) (initRunFromFrontier qa qa st1.hasL st1.qExt
          (if qa then (if !is_first && em_in != 1 then d.closeS else d).chargeXp 0 else if !is_first && em_in != 1 then d.closeS else d))) = true →
      poolLeBool DP10.leBool ((s3_table iid).poolAt g) (poolInitRunFromFrontier qa qa st1.hasL st1.qExt (poolPrepNonM1 qa true is_first em_in P0)) = true := by
    intro st1 g hglt h2; rw [s3_table, mkFixTableV2_poolAt hglt]
    simp only [hch0] at h2
    have h2' : P0.all (fun d => (decodePoolI s3_stMap s3_vecs (s3_pools.get (s3_nodePool iid g))).any
        (fun w => DP10.leBool w (initRunFromFrontier qa qa st1.hasL st1.qExt (if !is_first && em_in != 1 then d.closeS else d)))) = true := by
      rw [List.all_eq_true]; intro d hd; obtain ⟨vid, hvm, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 d hd)
      rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI s3_stMap (s3_vecs.get vid), List.mem_map.mpr ⟨vid, hvm, rfl⟩, hle⟩
    unfold poolPrepNonM1
    cases hcl : (!is_first && em_in != 1)
    · simp only [hcl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h2' ⊢; unfold poolInitRunFromFrontier; apply poolLeBool_paretoMap_fast_dp10; exact h2'
    · simp only [hcl, Bool.not_true, Bool.and_false, ↓reduceIte] at h2' ⊢; unfold poolInitRunFromFrontier poolCloseS13; apply poolLeBool_paretoMap2_fast; exact h2'
  refine ⟨hiid_lt, hem_out, hOutEx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨P0, qa, rfl, ?_, ?_, ?_, ?_⟩
    · intro st1 h3 h1L
      have hm : st1 ∈ [V10ColState.st2, .st1R, .st1X, .st0] := by clear * - h3 h1L; cases st1 <;> simp_all
      have h := List.all_eq_true.mp hiA st1 hm
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      exact ⟨h.1.1, hInitRunHelper st1 _ (lt_trans h.1.1 (by decide : s3_NA < s3_NG)) h.2⟩
    · intro st1 h1L
      have hm : st1 ∈ [V10ColState.st2, .st1R, .st1X, .st0, .st3] := by clear * - h1L; cases st1 <;> simp_all
      have h := List.all_eq_true.mp hiB st1 hm
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, hInitRunHelper st1 _ (lt_trans h.1.1.2 (by decide : s3_OFFL < s3_NG)) h.2⟩
    · intro st1 h3 h1L
      have hm : st1 ∈ [V10ColState.st2, .st1R, .st1X, .st0] := by clear * - h3 h1L; cases st1 <;> simp_all
      have h := List.all_eq_true.mp hiL st1 hm
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2, hInitRunHelper st1 _ (lt_trans h.1.1.2 (by decide : s3_OFFR < s3_NG)) h.2⟩
    · simp only [hch0] at hiL0
      have h2' : P0.all (fun d => (s3_o6L0 iid).any (fun w => DP6.leBool w (frontierToOpen6L0 qa (if !is_first && em_in != 1 then d.closeS else d)))) = true := by
        rw [List.all_eq_true]; intro d hd; obtain ⟨wi, hwm, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hiL0 d hd)
        rw [List.any_eq_true]; unfold s3_o6L0 decodePoolI6; exact ⟨decodeVecI6 wi, List.mem_map.mpr ⟨wi, hwm, rfl⟩, hle⟩
      unfold poolPrepNonM1 poolFrontierToOpen6L0
      cases hcl : (!is_first && em_in != 1)
      · simp only [hcl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h2' ⊢; apply poolLeBool_dp6_paretoMap_s3; exact h2'
      · simp only [hcl, Bool.not_true, Bool.and_false, ↓reduceIte] at h2' ⊢; unfold poolCloseS13; apply poolLeBool_paretoMap2_fast; exact h2'
  · -- 1. Branch 1A extraction
    intro kc ba fa l1s nc s c1 hsb hk hk1 hba hfa hl1 hnc htot g hlt lf rf l1t r1t hci
    have hglt : g < s3_NG := lt_trans hlt (by decide : s3_NA < s3_NG)
    obtain ⟨hph0, hkc, hfs, _, _, hl1', hnc', _⟩ := s3A_decode hsb hk hba hfa hl1 hnc hlt
    have hg_mem : g ∈ s3_tgtA.get (s3CidIdx cid) := by
      have ht := s3_tgt_all g hglt; unfold s3_checkTgtOne at ht; dsimp only at ht
      rw [show s3_gPh.get g = 0 from hph0, show s3_gKc.get g = kc from hkc, show s3_gFS.get g = s from hfs,
        show (s3_gMeta.get g / 2) % 2 = nc from hnc', show (s3_gMeta.get g / 2 / 2) % 4 = l1s from hl1'] at ht
      have hne0 : (kc == 0 || s.total != 3) = false := by simp [show kc ≠ 0 by omega, htot]
      simp only [beq_self_eq_true, ↓reduceIte, hne0, Bool.false_eq_true, List.elem_eq_mem, decide_eq_true_eq] at ht
      rw [hci]; exact ht
    have h1 := List.all_eq_true.mp hokA g hg_mem; rw [show s3_gFS.get g = s from hfs] at h1
    split_ifs at h1
    rw [s3_table, mkFixTableV2_poolAt hglt]
    exact s3_extByVExt_sound hem_le hpout_lt hpout_ne (by simpa using h1)
  · -- 2. Branch 1B extraction
    intro kc phB r_disj r_lag r_prev l1s r1s s hsb hk hph hrd hrl hrp hl1 hr1 g hlt lf rf l1t r1t hci
    have hglt : g < s3_NG := lt_trans hlt (by decide : s3_OFFL < s3_NG)
    obtain ⟨hph1, hkc, hfs, hphB', _, _, _, hl1', hr1'⟩ := s3B_decode hsb hk (Or.inr hph) hrd hrl hrp hl1 hr1 hlt
    have hph_ne0 : phB ≠ 0 := by rcases hph with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    have h270 : s3_gMeta.get g / 270 = s3_gMeta.get g / 3 / 5 / 3 / 3 / 2 := by omega
    have hg_mem : g ∈ s3_tgtB.get (s3CidIdx cid) := by
      have ht := s3_tgt_all g hglt; unfold s3_checkTgtOne at ht; dsimp only at ht
      rw [show s3_gPh.get g = 1 from hph1, show s3_gFS.get g = s from hfs,
        show s3_gMeta.get g % 3 = r1s from hr1', show (s3_gMeta.get g / 3) % 5 = l1s from hl1', h270,
        show s3_phBOfIdx (s3_gMeta.get g / 3 / 5 / 3 / 3 / 2) = phB from hphB'] at ht
      have hb0 : (phB == 0) = false := beq_false_of_ne hph_ne0
      simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hb0, List.elem_eq_mem, decide_eq_true_eq] at ht
      rw [hci]; exact ht
    have h1 := List.all_eq_true.mp hokB g hg_mem; rw [show s3_gKc.get g = kc from hkc, show s3_gFS.get g = s from hfs] at h1
    split_ifs at h1
    rw [s3_table, mkFixTableV2_poolAt hglt]
    exact s3_extByVExt_sound hem_le hpout_lt hpout_ne (by simpa using h1)
  · -- 3a. L -> open6
    intro kc l1s nc s hsb hk hl1 hnc hrn htot g hlt totL lf l1t lcls
    have hglt : g < s3_NG := lt_trans hlt (by decide : s3_OFFR < s3_NG)
    obtain ⟨hph2, hkc, hfs, hl1', hnc'⟩ := s3L_decode hsb hk hl1 hnc hlt
    set bidx := (totL * 3 + lcls) * 2 + (if s.prev.hasR then 1 else 0)
    have hb_lt : bidx < 12 := by
      have : lcls ≤ 2 := by dsimp [lcls]; split_ifs <;> omega
      change (totL * 3 + lcls) * 2 + (if s.prev.hasR then 1 else 0) < 12
      dsimp [totL]; cases s.prev.hasR <;> simp <;> omega
    have hg_mem : g ∈ s3_lBucket.get bidx := by
      have ht := s3_tgt_all g hglt; unfold s3_checkTgtOne at ht; dsimp only at ht
      rw [show s3_gPh.get g = 2 from hph2, show s3_gKc.get g = kc from hkc, show s3_gFS.get g = s from hfs,
        show s3_gMeta.get g % 2 = nc from hnc', show s3_gMeta.get g / 2 = l1s from hl1'] at ht
      simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hrn, List.elem_eq_mem, decide_eq_true_eq] at ht
      exact ht
    have hb_ok := List.all_eq_true.mp hiEO6 bidx (List.mem_range.mpr hb_lt)
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb_ok
    have hg_ok := List.all_eq_true.mp hb_ok.2 g hg_mem; rw [show s3_gKc.get g = kc from hkc, show s3_gFS.get g = s from hfs] at hg_ok
    by_cases hp0 : (s3_nodePool iid g == 0) = true
    · simp [hp0] at hg_ok
    · simp only [hp0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hg_ok
      have hj_eq := bsearchT16_24_sound hg_ok.1.2
      have hslot_eq : iid * 13 + bidx = iid * 13 + (totL * 3 + lcls) * 2 + (if s.prev.hasR = true then 1 else 0) := by
        dsimp [bidx]; omega
      rw [hslot_eq] at hb_ok hj_eq hg_ok
      rw [s3_table, mkFixTableV2_poolAt hglt, s3_open6]
      exact s3_checkExtO6At_sound hg_ok.1.2 hg_ok.1.1 hb_ok.1 hj_eq
  · -- 3b. open6 -> mid5 -> R
    intro totL lcls has_sL adjL adjR sAdj rAdj deg6 c1 htot hlc hne20 hc3 hsa hra hd6 s0 gR extU5
    have hc1m : c1 ∈ [V10ColState.st2, .st1L, .st1R, .st1X, .st0] := by clear * - hc3; cases c1 <;> simp_all
    have h1 := List.all_eq_true.mp hiM5BR lcls (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 totL (List.mem_range.mpr (by omega))
    have hne20b : (lcls == 2 && totL == 0) = false := by clear * - hne20; cases h1' : (lcls == 2) <;> cases h2' : (totL == 0) <;> simp_all
    simp only [hne20b, Bool.false_eq_true, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 c1 hc1m
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h3
    refine ⟨h3.1.1.1.1.1, h3.1.1.1.1.2, ?_⟩
    have h4 := List.all_eq_true.mp h3.1.2 has_sL (by cases has_sL <;> simp)
    by_cases ho0 : (s3_o6Slot.get (iid * 13 + (totL * 3 + lcls) * 2 + if has_sL = true then 1 else 0) == 0) = true
    · have ho0' := Nat.eq_of_beq_eq_true ho0; unfold s3_open6; rw [ho0', s3_o6_0]; rfl
    · simp only [ho0, Bool.false_eq_true, ↓reduceIte] at h4
      have h5 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h4 adjL (by cases adjL <;> simp)) adjR (by cases adjR <;> simp)) sAdj (by cases sAdj <;> simp)) rAdj (by cases rAdj <;> simp)) deg6 (by cases deg6 <;> simp)
      have hguard : ((sAdj && !has_sL) || (rAdj && !c1.hasL) || (deg6 && !(has_sL && c1.hasL && adjL && adjR && sAdj && rAdj))) = false := by
        clear * - hsa hra hd6; cases sAdj <;> cases has_sL <;> cases rAdj <;> cases hcl : c1.hasL <;> cases deg6 <;> cases adjL <;> cases adjR <;> simp_all
      simp only [hguard, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h5
      have hj_eq := bsearchT16_24_sound h5.1.2
      have hext_lt : extU5 < 5 := by dsimp [extU5]; cases deg6 <;> cases adjL <;> cases adjR <;> cases sAdj <;> cases rAdj <;> decide
      have hq_lt : (if c1 == .st1X then 1 else 0) < 2 := by cases c1 <;> decide
      rw [s3_table, mkFixTableV2_poolAt h3.1.1.1.1.2, s3_open6]
      exact s3_checkMid5At_sound h5.1.2 hext_lt hq_lt h5.1.1 h3.1.1.1.2 hj_eq
  · -- 3c. open6 (L4>=1) -> midNt
    intro totL lcls aw aqL has_sL sa htot hlc hsa extWa
    have h1 := List.all_eq_true.mp hiPhA totL (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 lcls (List.mem_range.mpr (by omega))
    have h3 := List.all_eq_true.mp h2 aw (by cases aw <;> simp)
    rw [Bool.and_eq_true, decide_eq_true_eq] at h3
    have h4 := List.all_eq_true.mp (List.all_eq_true.mp h3.2 aqL (by cases aqL <;> simp)) has_sL (by cases has_sL <;> simp)
    by_cases ho0 : (s3_o6Slot.get (iid * 13 + (totL * 3 + lcls) * 2 + if has_sL = true then 1 else 0) == 0) = true
    · have ho0' := Nat.eq_of_beq_eq_true ho0; unfold s3_open6; rw [ho0', s3_o6_0]; rfl
    · simp only [ho0, Bool.false_eq_true, ↓reduceIte] at h4
      have h5 := List.all_eq_true.mp h4 sa (by cases sa <;> simp)
      have hguard : (sa && !has_sL) = false := by clear * - hsa; cases sa <;> cases has_sL <;> simp_all
      simp only [hguard, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h5
      have hj_eq := bsearchT16_24_sound h5.1.2
      have hext_lt : extWa < 5 := by dsimp [extWa]; cases aqL <;> cases sa <;> cases aw <;> decide
      rw [s3_open6, s3_midNt]
      exact s3_checkPhAAt_sound h5.1.2 hext_lt h5.1.1 h3.1 (by simpa using hj_eq)
  · -- 3d. o6L0 (L4=0) -> midNt
    intro aw aqL extWa
    have h1 := List.all_eq_true.mp hiPhAL0 aw (by cases aw <;> simp)
    by_cases ho0 : (s3_o6Slot.get (iid * 13 + 12) == 0) = true
    · simp [ho0] at h1
    · simp only [ho0, Bool.false_eq_true, ↓reduceIte] at h1
      have h2 := List.all_eq_true.mp h1 aqL (by cases aqL <;> simp)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have hj_eq := bsearchT16_24_sound h2.1.2
      have hext_lt : extWa < 5 := by dsimp [extWa]; cases aqL <;> cases aw <;> decide
      rw [s3_o6L0, s3_midNt]
      exact s3_checkPhAAt_sound h2.1.2 hext_lt h2.1.1.1 h2.1.1.2 (by simpa [Nat.zero_mul, Nat.zero_add] using hj_eq)
  · -- 3e. midNt -> R
    intro totL lcls aw aqR ra c1 htot hlc hne20 hc3 hra s0 gR extWb
    have hc1m : c1 ∈ [V10ColState.st2, .st1L, .st1R, .st1X, .st0] := by clear * - hc3; cases c1 <;> simp_all
    have h1 := List.all_eq_true.mp hiM5BR lcls (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 totL (List.mem_range.mpr (by omega))
    have hne20b : (lcls == 2 && totL == 0) = false := by clear * - hne20; cases h1' : (lcls == 2) <;> cases h2' : (totL == 0) <;> simp_all
    simp only [hne20b, Bool.false_eq_true, ↓reduceIte] at h2
    have h3 := List.all_eq_true.mp h2 c1 hc1m
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h3
    refine ⟨h3.1.1.1.1.1, h3.1.1.1.1.2, ?_⟩
    have h4 := List.all_eq_true.mp h3.2 aw (by cases aw <;> simp)
    by_cases hm0 : (s3_midSlot.get (iid * 12 + (totL * 3 + lcls) * 2 + if aw = true then 1 else 0) == 0) = true
    · have hm0' := Nat.eq_of_beq_eq_true hm0; unfold s3_midNt; rw [hm0', s3_mid_0]; rfl
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h4
      have h5 := List.all_eq_true.mp (List.all_eq_true.mp h4 aqR (by cases aqR <;> simp)) ra (by cases ra <;> simp)
      have hguard : (ra && !c1.hasL) = false := by clear * - hra; cases ra <;> cases hcl : c1.hasL <;> simp_all
      simp only [hguard, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h5
      have hj_eq := bsearchT16_24_sound h5.1.2
      have hext_lt : extWb < 5 := by dsimp [extWb]; cases aw <;> cases aqR <;> cases ra <;> decide
      have hq_lt : (if c1 == .st1X then 1 else 0) < 2 := by cases c1 <;> decide
      rw [s3_table, mkFixTableV2_poolAt h3.1.1.1.1.2, s3_midNt]
      exact s3_checkPhBRAt_sound h5.1.2 hext_lt hq_lt h5.1.1 h3.1.1.1.2 hj_eq
  · -- 3f. midNt (R4=0, totL=1) -> Pout
    intro lcls aw aqR hcl extWb
    have hcond : (cid == 359 || cid == 353 || cid == 352) = true ∧ (if cid == 359 then 1 else if cid == 353 then 2 else 0) = lcls := by
      rcases hcl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    rw [hcond.1] at hokR0; simp only [↓reduceIte, hcond.2] at hokR0
    have h1 := List.all_eq_true.mp hokR0 aw (by cases aw <;> simp)
    by_cases hm0 : (s3_midSlot.get (s3_edgeIid.get eid * 12 + (3 + lcls) * 2 + if aw = true then 1 else 0) == 0) = true
    · have hm0' := Nat.eq_of_beq_eq_true hm0; unfold s3_midNt
      have hidx_eq : iid * 12 + (1 * 3 + lcls) * 2 + (if aw = true then 1 else 0) =
          s3_edgeIid.get eid * 12 + (3 + lcls) * 2 + (if aw = true then 1 else 0) := rfl
      rw [hidx_eq, hm0', s3_mid_0]; rfl
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h1
      have h2 := List.all_eq_true.mp h1 aqR (by cases aqR <;> simp)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have hj_eq := bsearchT16_24_sound h2.1.2
      have hext_lt : extWb < 5 := by dsimp [extWb]; cases aw <;> cases aqR <;> decide
      unfold s3_midNt; simpa using s3_checkPhBR0At_sound h2.1.2 hext_lt h2.1.1 hpout_lt hj_eq
  · -- 3g. R -> Pout
    intro lcls kc nc s hsb hlc hk hnc htot g hlt rf r1t hne355 hci
    obtain ⟨hph3, hlc', hkc, hfs, hnc'⟩ := s3R_decode hsb hlc hk hnc hlt
    have hg_mem : g ∈ s3_tgtR.get (s3CidIdx cid) := by
      have ht := s3_tgt_all g hlt; unfold s3_checkTgtOne at ht; dsimp only at ht
      rw [show s3_gPh.get g = 3 from hph3, show s3_gLcls.get g = lcls from hlc', show s3_gKc.get g = kc from hkc,
        show s3_gFS.get g = s from hfs, show s3_gMeta.get g = nc from hnc'] at ht
      have hne1 : (s.rClosed + s.rTele != 1) = false := by simp [htot]
      simp only [show (3 == 0) = false from rfl, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, hne1, List.elem_eq_mem, decide_eq_true_eq] at ht
      rw [hci]; exact ht
    have h1 := List.all_eq_true.mp hokR g hg_mem; rw [show s3_gKc.get g = kc from hkc, show s3_gFS.get g = s from hfs] at h1
    split_ifs at h1
    rw [s3_table, mkFixTableV2_poolAt hlt]
    exact s3_extByVExt_sound hem_le hpout_lt hpout_ne (by simpa using h1)

end Erdos1066.Lower19_72.CertRuleS3
