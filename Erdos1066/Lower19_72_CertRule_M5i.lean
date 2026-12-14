module

public import Erdos1066.Lower19_72_CertRule_M5i_Chk0
public import Erdos1066.Lower19_72_CertRule_M5i_Chk1
public import Erdos1066.Lower19_72_CertRule_M5i_Chk2
public import Erdos1066.Lower19_72_CertRule_M5i_Chk3
public import Erdos1066.Lower19_72_CertRule_M5i_EdgeChk
public import Erdos1066.Lower19_72_CertRule_Tails_CornerL

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleM5i

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPM1 (DP14)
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

private theorem m5i_meta_all : ∀ i < 10865, (m5i_checkMetaOne) i = true := fun i hi =>
  if h : i < 5148 then
    if h : i < 2288 then
      (if h : i < 1144 then (if h : i < 572 then checkRangeFast_sound m5i_meta_chk_0 (by omega) (by omega) else checkRangeFast_sound m5i_meta_chk_1 (by omega) (by omega)) else (if h : i < 1716 then checkRangeFast_sound m5i_meta_chk_2 (by omega) (by omega) else checkRangeFast_sound m5i_meta_chk_3 (by omega) (by omega)))
    else
      (if h : i < 3432 then (if h : i < 2860 then checkRangeFast_sound m5i_meta_chk_4 (by omega) (by omega) else checkRangeFast_sound m5i_meta_chk_5 (by omega) (by omega)) else (if h : i < 4004 then checkRangeFast_sound m5i_meta_chk_6 (by omega) (by omega) else (if h : i < 4576 then checkRangeFast_sound m5i_meta_chk_7 (by omega) (by omega) else checkRangeFast_sound m5i_meta_chk_8 (by omega) (by omega))))
  else
    if h : i < 8008 then
      (if h : i < 6292 then (if h : i < 5720 then checkRangeFast_sound m5i_meta_chk_9 (by omega) (by omega) else checkRangeFast_sound m5i_meta_chk_10 (by omega) (by omega)) else (if h : i < 6864 then checkRangeFast_sound m5i_meta_chk_11 (by omega) (by omega) else (if h : i < 7436 then checkRangeFast_sound m5i_meta_chk_12 (by omega) (by omega) else checkRangeFast_sound m5i_meta_chk_13 (by omega) (by omega))))
    else
      (if h : i < 9152 then (if h : i < 8580 then checkRangeFast_sound m5i_meta_chk_14 (by omega) (by omega) else checkRangeFast_sound m5i_meta_chk_15 (by omega) (by omega)) else (if h : i < 9723 then checkRangeFast_sound m5i_meta_chk_16 (by omega) (by omega) else (if h : i < 10294 then checkRangeFast_sound m5i_meta_chk_17 (by omega) (by omega) else checkRangeFast_sound m5i_meta_chk_18 (by omega) (by omega))))

private theorem m5i_tgt_all : ∀ i < 10865, (m5i_checkTgtOne) i = true := fun i hi =>
  if h : i < 5433 then
    (if h : i < 2329 then (if h : i < 777 then checkRangeFast_sound m5i_tgt_chk_0 (by omega) (by omega) else (if h : i < 1553 then checkRangeFast_sound m5i_tgt_chk_1 (by omega) (by omega) else checkRangeFast_sound m5i_tgt_chk_2 (by omega) (by omega))) else (if h : i < 3881 then (if h : i < 3105 then checkRangeFast_sound m5i_tgt_chk_3 (by omega) (by omega) else checkRangeFast_sound m5i_tgt_chk_4 (by omega) (by omega)) else (if h : i < 4657 then checkRangeFast_sound m5i_tgt_chk_5 (by omega) (by omega) else checkRangeFast_sound m5i_tgt_chk_6 (by omega) (by omega))))
  else
    (if h : i < 7761 then (if h : i < 6209 then checkRangeFast_sound m5i_tgt_chk_7 (by omega) (by omega) else (if h : i < 6985 then checkRangeFast_sound m5i_tgt_chk_8 (by omega) (by omega) else checkRangeFast_sound m5i_tgt_chk_9 (by omega) (by omega))) else (if h : i < 9313 then (if h : i < 8537 then checkRangeFast_sound m5i_tgt_chk_10 (by omega) (by omega) else checkRangeFast_sound m5i_tgt_chk_11 (by omega) (by omega)) else (if h : i < 10089 then checkRangeFast_sound m5i_tgt_chk_12 (by omega) (by omega) else checkRangeFast_sound m5i_tgt_chk_13 (by omega) (by omega))))

private theorem m5i_canon_all : ∀ i < 17, (m5i_checkCanonItemOne) i = true := fun i hi =>
  (if h : i < 9 then (if h : i < 3 then checkRangeFast_sound m5i_canon_chk_0 (by omega) (by omega) else (if h : i < 6 then checkRangeFast_sound m5i_canon_chk_1 (by omega) (by omega) else checkRangeFast_sound m5i_canon_chk_2 (by omega) (by omega))) else (if h : i < 12 then checkRangeFast_sound m5i_canon_chk_3 (by omega) (by omega) else (if h : i < 15 then checkRangeFast_sound m5i_canon_chk_4 (by omega) (by omega) else checkRangeFast_sound m5i_canon_chk_5 (by omega) (by omega))))

private theorem m5i_outPool_all : ∀ i < 2543, (m5i_checkOutPoolOne) i = true := fun i hi =>
  if h : i < 1157 then
    (if h : i < 464 then (if h : i < 232 then checkRangeFast_sound m5i_outPool_chk_0 (by omega) (by omega) else checkRangeFast_sound m5i_outPool_chk_1 (by omega) (by omega)) else (if h : i < 695 then checkRangeFast_sound m5i_outPool_chk_2 (by omega) (by omega) else (if h : i < 926 then checkRangeFast_sound m5i_outPool_chk_3 (by omega) (by omega) else checkRangeFast_sound m5i_outPool_chk_4 (by omega) (by omega))))
  else
    (if h : i < 1850 then (if h : i < 1388 then checkRangeFast_sound m5i_outPool_chk_5 (by omega) (by omega) else (if h : i < 1619 then checkRangeFast_sound m5i_outPool_chk_6 (by omega) (by omega) else checkRangeFast_sound m5i_outPool_chk_7 (by omega) (by omega))) else (if h : i < 2081 then checkRangeFast_sound m5i_outPool_chk_8 (by omega) (by omega) else (if h : i < 2312 then checkRangeFast_sound m5i_outPool_chk_9 (by omega) (by omega) else checkRangeFast_sound m5i_outPool_chk_10 (by omega) (by omega))))

private theorem m5i_stbl_all : ∀ i < 25, (checkStepTblRow m5i_stMap m5i_rcps m5i_stepTbl m5i_Ns) i = true := fun i hi =>
  (if h : i < 13 then (if h : i < 7 then checkRangeFast_sound m5i_stbl_chk_0 (by omega) (by omega) else checkRangeFast_sound m5i_stbl_chk_1 (by omega) (by omega)) else (if h : i < 19 then checkRangeFast_sound m5i_stbl_chk_2 (by omega) (by omega) else checkRangeFast_sound m5i_stbl_chk_3 (by omega) (by omega)))

private theorem m5i_exttbl_all : ∀ i < 96, (m5i_checkExtTblRow) i = true := fun i hi =>
  (if h : i < 48 then (if h : i < 16 then checkRangeFast_sound m5i_exttbl_chk_0 (by omega) (by omega) else (if h : i < 32 then checkRangeFast_sound m5i_exttbl_chk_1 (by omega) (by omega) else checkRangeFast_sound m5i_exttbl_chk_2 (by omega) (by omega))) else (if h : i < 64 then checkRangeFast_sound m5i_exttbl_chk_3 (by omega) (by omega) else (if h : i < 80 then checkRangeFast_sound m5i_exttbl_chk_4 (by omega) (by omega) else checkRangeFast_sound m5i_exttbl_chk_5 (by omega) (by omega))))

private theorem m5i_eo6tbl_all : ∀ i < 32, (m5i_checkExtO6TblRow) i = true := fun i hi =>
  (if h : i < 16 then (if h : i < 8 then checkRangeFast_sound m5i_eo6tbl_chk_0 (by omega) (by omega) else checkRangeFast_sound m5i_eo6tbl_chk_1 (by omega) (by omega)) else (if h : i < 24 then checkRangeFast_sound m5i_eo6tbl_chk_2 (by omega) (by omega) else checkRangeFast_sound m5i_eo6tbl_chk_3 (by omega) (by omega)))

private theorem m5i_brtbl_all : ∀ i < 640, (m5i_checkBrTblRow) i = true := fun i hi =>
  if h : i < 367 then
    if h : i < 189 then
      if h : i < 84 then
        (if h : i < 42 then (if h : i < 12 then checkRangeFast_sound m5i_brtbl_chk_0 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_1 (by omega) (by omega)) else (if h : i < 54 then checkRangeFast_sound m5i_brtbl_chk_2 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_3 (by omega) (by omega)))
      else
        (if h : i < 125 then (if h : i < 96 then checkRangeFast_sound m5i_brtbl_chk_4 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_5 (by omega) (by omega)) else (if h : i < 145 then checkRangeFast_sound m5i_brtbl_chk_6 (by omega) (by omega) else (if h : i < 169 then checkRangeFast_sound m5i_brtbl_chk_7 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_8 (by omega) (by omega))))
    else
      if h : i < 269 then
        (if h : i < 229 then (if h : i < 209 then checkRangeFast_sound m5i_brtbl_chk_9 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_10 (by omega) (by omega)) else (if h : i < 249 then checkRangeFast_sound m5i_brtbl_chk_11 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_12 (by omega) (by omega)))
      else
        (if h : i < 309 then (if h : i < 289 then checkRangeFast_sound m5i_brtbl_chk_13 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_14 (by omega) (by omega)) else (if h : i < 329 then checkRangeFast_sound m5i_brtbl_chk_15 (by omega) (by omega) else (if h : i < 347 then checkRangeFast_sound m5i_brtbl_chk_16 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_17 (by omega) (by omega))))
  else
    if h : i < 514 then
      if h : i < 426 then
        (if h : i < 404 then (if h : i < 385 then checkRangeFast_sound m5i_brtbl_chk_18 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_19 (by omega) (by omega)) else (if h : i < 414 then checkRangeFast_sound m5i_brtbl_chk_20 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_21 (by omega) (by omega)))
      else
        (if h : i < 463 then (if h : i < 445 then checkRangeFast_sound m5i_brtbl_chk_22 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_23 (by omega) (by omega)) else (if h : i < 481 then checkRangeFast_sound m5i_brtbl_chk_24 (by omega) (by omega) else (if h : i < 497 then checkRangeFast_sound m5i_brtbl_chk_25 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_26 (by omega) (by omega))))
    else
      if h : i < 583 then
        (if h : i < 543 then (if h : i < 527 then checkRangeFast_sound m5i_brtbl_chk_27 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_28 (by omega) (by omega)) else (if h : i < 553 then checkRangeFast_sound m5i_brtbl_chk_29 (by omega) (by omega) else (if h : i < 568 then checkRangeFast_sound m5i_brtbl_chk_30 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_31 (by omega) (by omega))))
      else
        (if h : i < 607 then (if h : i < 593 then checkRangeFast_sound m5i_brtbl_chk_32 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_33 (by omega) (by omega)) else (if h : i < 621 then checkRangeFast_sound m5i_brtbl_chk_34 (by omega) (by omega) else (if h : i < 631 then checkRangeFast_sound m5i_brtbl_chk_35 (by omega) (by omega) else checkRangeFast_sound m5i_brtbl_chk_36 (by omega) (by omega))))

private theorem m5i_vst_all : ∀ i < 266139, (checkVStepAt m5i_Ns m5i_Nrcp m5i_vecs m5i_stepTbl m5i_vStep) i = true := fun i hi =>
  if h : i < 121792 then
    if h : i < 56742 then
      if h : i < 27822 then
        if h : i < 13164 then
          if h : i < 6002 then
            if h : i < 2793 then
              if h : i < 1271 then
                if h : i < 662 then
                  (if h : i < 285 then (if h : i < 83 then checkRangeFast_sound m5i_vst_chk_0 (by omega) (by omega) else (if h : i < 184 then checkRangeFast_sound m5i_vst_chk_1 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_2 (by omega) (by omega))) else (if h : i < 489 then (if h : i < 387 then checkRangeFast_sound m5i_vst_chk_3 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_4 (by omega) (by omega)) else (if h : i < 571 then checkRangeFast_sound m5i_vst_chk_5 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_6 (by omega) (by omega))))
                else
                  (if h : i < 923 then (if h : i < 731 then checkRangeFast_sound m5i_vst_chk_7 (by omega) (by omega) else (if h : i < 827 then checkRangeFast_sound m5i_vst_chk_8 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_9 (by omega) (by omega))) else (if h : i < 1110 then (if h : i < 1014 then checkRangeFast_sound m5i_vst_chk_10 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_11 (by omega) (by omega)) else (if h : i < 1176 then checkRangeFast_sound m5i_vst_chk_12 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_13 (by omega) (by omega))))
              else
                if h : i < 1965 then
                  (if h : i < 1576 then (if h : i < 1358 then checkRangeFast_sound m5i_vst_chk_14 (by omega) (by omega) else (if h : i < 1467 then checkRangeFast_sound m5i_vst_chk_15 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_16 (by omega) (by omega))) else (if h : i < 1786 then (if h : i < 1680 then checkRangeFast_sound m5i_vst_chk_17 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_18 (by omega) (by omega)) else (if h : i < 1874 then checkRangeFast_sound m5i_vst_chk_19 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_20 (by omega) (by omega))))
                else
                  (if h : i < 2421 then (if h : i < 2166 then (if h : i < 2058 then checkRangeFast_sound m5i_vst_chk_21 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_22 (by omega) (by omega)) else (if h : i < 2288 then checkRangeFast_sound m5i_vst_chk_23 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_24 (by omega) (by omega))) else (if h : i < 2588 then (if h : i < 2493 then checkRangeFast_sound m5i_vst_chk_25 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_26 (by omega) (by omega)) else (if h : i < 2692 then checkRangeFast_sound m5i_vst_chk_27 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_28 (by omega) (by omega))))
            else
              if h : i < 4407 then
                if h : i < 3497 then
                  (if h : i < 3105 then (if h : i < 2896 then checkRangeFast_sound m5i_vst_chk_29 (by omega) (by omega) else (if h : i < 3006 then checkRangeFast_sound m5i_vst_chk_30 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_31 (by omega) (by omega))) else (if h : i < 3327 then (if h : i < 3221 then checkRangeFast_sound m5i_vst_chk_32 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_33 (by omega) (by omega)) else (if h : i < 3418 then checkRangeFast_sound m5i_vst_chk_34 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_35 (by omega) (by omega))))
                else
                  (if h : i < 3909 then (if h : i < 3702 then (if h : i < 3590 then checkRangeFast_sound m5i_vst_chk_36 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_37 (by omega) (by omega)) else (if h : i < 3803 then checkRangeFast_sound m5i_vst_chk_38 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_39 (by omega) (by omega))) else (if h : i < 4153 then (if h : i < 4010 then checkRangeFast_sound m5i_vst_chk_40 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_41 (by omega) (by omega)) else (if h : i < 4279 then checkRangeFast_sound m5i_vst_chk_42 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_43 (by omega) (by omega))))
              else
                if h : i < 5079 then
                  (if h : i < 4694 then (if h : i < 4491 then checkRangeFast_sound m5i_vst_chk_44 (by omega) (by omega) else (if h : i < 4584 then checkRangeFast_sound m5i_vst_chk_45 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_46 (by omega) (by omega))) else (if h : i < 4879 then (if h : i < 4783 then checkRangeFast_sound m5i_vst_chk_47 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_48 (by omega) (by omega)) else (if h : i < 4985 then checkRangeFast_sound m5i_vst_chk_49 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_50 (by omega) (by omega))))
                else
                  (if h : i < 5536 then (if h : i < 5294 then (if h : i < 5185 then checkRangeFast_sound m5i_vst_chk_51 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_52 (by omega) (by omega)) else (if h : i < 5413 then checkRangeFast_sound m5i_vst_chk_53 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_54 (by omega) (by omega))) else (if h : i < 5785 then (if h : i < 5669 then checkRangeFast_sound m5i_vst_chk_55 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_56 (by omega) (by omega)) else (if h : i < 5905 then checkRangeFast_sound m5i_vst_chk_57 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_58 (by omega) (by omega))))
          else
            if h : i < 9342 then
              if h : i < 7630 then
                if h : i < 6694 then
                  (if h : i < 6296 then (if h : i < 6097 then checkRangeFast_sound m5i_vst_chk_59 (by omega) (by omega) else (if h : i < 6193 then checkRangeFast_sound m5i_vst_chk_60 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_61 (by omega) (by omega))) else (if h : i < 6480 then (if h : i < 6395 then checkRangeFast_sound m5i_vst_chk_62 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_63 (by omega) (by omega)) else (if h : i < 6590 then checkRangeFast_sound m5i_vst_chk_64 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_65 (by omega) (by omega))))
                else
                  (if h : i < 7116 then (if h : i < 6901 then (if h : i < 6786 then checkRangeFast_sound m5i_vst_chk_66 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_67 (by omega) (by omega)) else (if h : i < 7007 then checkRangeFast_sound m5i_vst_chk_68 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_69 (by omega) (by omega))) else (if h : i < 7373 then (if h : i < 7244 then checkRangeFast_sound m5i_vst_chk_70 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_71 (by omega) (by omega)) else (if h : i < 7500 then checkRangeFast_sound m5i_vst_chk_72 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_73 (by omega) (by omega))))
              else
                if h : i < 8450 then
                  (if h : i < 7994 then (if h : i < 7762 then checkRangeFast_sound m5i_vst_chk_74 (by omega) (by omega) else (if h : i < 7890 then checkRangeFast_sound m5i_vst_chk_75 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_76 (by omega) (by omega))) else (if h : i < 8192 then (if h : i < 8088 then checkRangeFast_sound m5i_vst_chk_77 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_78 (by omega) (by omega)) else (if h : i < 8312 then checkRangeFast_sound m5i_vst_chk_79 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_80 (by omega) (by omega))))
                else
                  (if h : i < 8891 then (if h : i < 8687 then (if h : i < 8560 then checkRangeFast_sound m5i_vst_chk_81 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_82 (by omega) (by omega)) else (if h : i < 8787 then checkRangeFast_sound m5i_vst_chk_83 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_84 (by omega) (by omega))) else (if h : i < 9110 then (if h : i < 9009 then checkRangeFast_sound m5i_vst_chk_85 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_86 (by omega) (by omega)) else (if h : i < 9228 then checkRangeFast_sound m5i_vst_chk_87 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_88 (by omega) (by omega))))
            else
              if h : i < 11247 then
                if h : i < 10308 then
                  (if h : i < 9770 then (if h : i < 9472 then checkRangeFast_sound m5i_vst_chk_89 (by omega) (by omega) else (if h : i < 9625 then checkRangeFast_sound m5i_vst_chk_90 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_91 (by omega) (by omega))) else (if h : i < 10035 then (if h : i < 9887 then checkRangeFast_sound m5i_vst_chk_92 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_93 (by omega) (by omega)) else (if h : i < 10177 then checkRangeFast_sound m5i_vst_chk_94 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_95 (by omega) (by omega))))
                else
                  (if h : i < 10749 then (if h : i < 10524 then (if h : i < 10411 then checkRangeFast_sound m5i_vst_chk_96 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_97 (by omega) (by omega)) else (if h : i < 10644 then checkRangeFast_sound m5i_vst_chk_98 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_99 (by omega) (by omega))) else (if h : i < 11012 then (if h : i < 10884 then checkRangeFast_sound m5i_vst_chk_100 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_101 (by omega) (by omega)) else (if h : i < 11134 then checkRangeFast_sound m5i_vst_chk_102 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_103 (by omega) (by omega))))
              else
                if h : i < 12123 then
                  (if h : i < 11616 then (if h : i < 11383 then checkRangeFast_sound m5i_vst_chk_104 (by omega) (by omega) else (if h : i < 11510 then checkRangeFast_sound m5i_vst_chk_105 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_106 (by omega) (by omega))) else (if h : i < 11851 then (if h : i < 11727 then checkRangeFast_sound m5i_vst_chk_107 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_108 (by omega) (by omega)) else (if h : i < 11995 then checkRangeFast_sound m5i_vst_chk_109 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_110 (by omega) (by omega))))
                else
                  (if h : i < 12650 then (if h : i < 12402 then (if h : i < 12261 then checkRangeFast_sound m5i_vst_chk_111 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_112 (by omega) (by omega)) else (if h : i < 12522 then checkRangeFast_sound m5i_vst_chk_113 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_114 (by omega) (by omega))) else (if h : i < 12916 then (if h : i < 12780 then checkRangeFast_sound m5i_vst_chk_115 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_116 (by omega) (by omega)) else (if h : i < 13051 then checkRangeFast_sound m5i_vst_chk_117 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_118 (by omega) (by omega))))
        else
          if h : i < 20459 then
            if h : i < 16750 then
              if h : i < 14927 then
                if h : i < 14011 then
                  (if h : i < 13507 then (if h : i < 13272 then checkRangeFast_sound m5i_vst_chk_119 (by omega) (by omega) else (if h : i < 13405 then checkRangeFast_sound m5i_vst_chk_120 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_121 (by omega) (by omega))) else (if h : i < 13761 then (if h : i < 13633 then checkRangeFast_sound m5i_vst_chk_122 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_123 (by omega) (by omega)) else (if h : i < 13889 then checkRangeFast_sound m5i_vst_chk_124 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_125 (by omega) (by omega))))
                else
                  (if h : i < 14382 then (if h : i < 14148 then checkRangeFast_sound m5i_vst_chk_126 (by omega) (by omega) else (if h : i < 14266 then checkRangeFast_sound m5i_vst_chk_127 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_128 (by omega) (by omega))) else (if h : i < 14656 then (if h : i < 14522 then checkRangeFast_sound m5i_vst_chk_129 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_130 (by omega) (by omega)) else (if h : i < 14779 then checkRangeFast_sound m5i_vst_chk_131 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_132 (by omega) (by omega))))
              else
                if h : i < 15848 then
                  (if h : i < 15343 then (if h : i < 15068 then checkRangeFast_sound m5i_vst_chk_133 (by omega) (by omega) else (if h : i < 15220 then checkRangeFast_sound m5i_vst_chk_134 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_135 (by omega) (by omega))) else (if h : i < 15599 then (if h : i < 15465 then checkRangeFast_sound m5i_vst_chk_136 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_137 (by omega) (by omega)) else (if h : i < 15725 then checkRangeFast_sound m5i_vst_chk_138 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_139 (by omega) (by omega))))
                else
                  (if h : i < 16287 then (if h : i < 16058 then (if h : i < 15943 then checkRangeFast_sound m5i_vst_chk_140 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_141 (by omega) (by omega)) else (if h : i < 16177 then checkRangeFast_sound m5i_vst_chk_142 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_143 (by omega) (by omega))) else (if h : i < 16529 then (if h : i < 16408 then checkRangeFast_sound m5i_vst_chk_144 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_145 (by omega) (by omega)) else (if h : i < 16630 then checkRangeFast_sound m5i_vst_chk_146 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_147 (by omega) (by omega))))
            else
              if h : i < 18602 then
                if h : i < 17655 then
                  (if h : i < 17095 then (if h : i < 16844 then checkRangeFast_sound m5i_vst_chk_148 (by omega) (by omega) else (if h : i < 16969 then checkRangeFast_sound m5i_vst_chk_149 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_150 (by omega) (by omega))) else (if h : i < 17375 then (if h : i < 17233 then checkRangeFast_sound m5i_vst_chk_151 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_152 (by omega) (by omega)) else (if h : i < 17513 then checkRangeFast_sound m5i_vst_chk_153 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_154 (by omega) (by omega))))
                else
                  (if h : i < 18164 then (if h : i < 17921 then (if h : i < 17793 then checkRangeFast_sound m5i_vst_chk_155 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_156 (by omega) (by omega)) else (if h : i < 18037 then checkRangeFast_sound m5i_vst_chk_157 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_158 (by omega) (by omega))) else (if h : i < 18383 then (if h : i < 18278 then checkRangeFast_sound m5i_vst_chk_159 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_160 (by omega) (by omega)) else (if h : i < 18468 then checkRangeFast_sound m5i_vst_chk_161 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_162 (by omega) (by omega))))
              else
                if h : i < 19462 then
                  (if h : i < 18960 then (if h : i < 18720 then checkRangeFast_sound m5i_vst_chk_163 (by omega) (by omega) else (if h : i < 18829 then checkRangeFast_sound m5i_vst_chk_164 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_165 (by omega) (by omega))) else (if h : i < 19217 then (if h : i < 19092 then checkRangeFast_sound m5i_vst_chk_166 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_167 (by omega) (by omega)) else (if h : i < 19336 then checkRangeFast_sound m5i_vst_chk_168 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_169 (by omega) (by omega))))
                else
                  (if h : i < 19960 then (if h : i < 19711 then (if h : i < 19584 then checkRangeFast_sound m5i_vst_chk_170 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_171 (by omega) (by omega)) else (if h : i < 19840 then checkRangeFast_sound m5i_vst_chk_172 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_173 (by omega) (by omega))) else (if h : i < 20222 then (if h : i < 20095 then checkRangeFast_sound m5i_vst_chk_174 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_175 (by omega) (by omega)) else (if h : i < 20344 then checkRangeFast_sound m5i_vst_chk_176 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_177 (by omega) (by omega))))
          else
            if h : i < 24058 then
              if h : i < 22186 then
                if h : i < 21253 then
                  (if h : i < 20791 then (if h : i < 20581 then checkRangeFast_sound m5i_vst_chk_178 (by omega) (by omega) else (if h : i < 20675 then checkRangeFast_sound m5i_vst_chk_179 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_180 (by omega) (by omega))) else (if h : i < 21035 then (if h : i < 20909 then checkRangeFast_sound m5i_vst_chk_181 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_182 (by omega) (by omega)) else (if h : i < 21140 then checkRangeFast_sound m5i_vst_chk_183 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_184 (by omega) (by omega))))
                else
                  (if h : i < 21726 then (if h : i < 21480 then (if h : i < 21375 then checkRangeFast_sound m5i_vst_chk_185 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_186 (by omega) (by omega)) else (if h : i < 21610 then checkRangeFast_sound m5i_vst_chk_187 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_188 (by omega) (by omega))) else (if h : i < 21947 then (if h : i < 21829 then checkRangeFast_sound m5i_vst_chk_189 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_190 (by omega) (by omega)) else (if h : i < 22074 then checkRangeFast_sound m5i_vst_chk_191 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_192 (by omega) (by omega))))
              else
                if h : i < 23049 then
                  (if h : i < 22571 then (if h : i < 22310 then checkRangeFast_sound m5i_vst_chk_193 (by omega) (by omega) else (if h : i < 22438 then checkRangeFast_sound m5i_vst_chk_194 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_195 (by omega) (by omega))) else (if h : i < 22842 then (if h : i < 22726 then checkRangeFast_sound m5i_vst_chk_196 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_197 (by omega) (by omega)) else (if h : i < 22933 then checkRangeFast_sound m5i_vst_chk_198 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_199 (by omega) (by omega))))
                else
                  (if h : i < 23526 then (if h : i < 23288 then (if h : i < 23175 then checkRangeFast_sound m5i_vst_chk_200 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_201 (by omega) (by omega)) else (if h : i < 23403 then checkRangeFast_sound m5i_vst_chk_202 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_203 (by omega) (by omega))) else (if h : i < 23806 then (if h : i < 23664 then checkRangeFast_sound m5i_vst_chk_204 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_205 (by omega) (by omega)) else (if h : i < 23926 then checkRangeFast_sound m5i_vst_chk_206 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_207 (by omega) (by omega))))
            else
              if h : i < 25951 then
                if h : i < 24951 then
                  (if h : i < 24425 then (if h : i < 24185 then checkRangeFast_sound m5i_vst_chk_208 (by omega) (by omega) else (if h : i < 24298 then checkRangeFast_sound m5i_vst_chk_209 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_210 (by omega) (by omega))) else (if h : i < 24681 then (if h : i < 24549 then checkRangeFast_sound m5i_vst_chk_211 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_212 (by omega) (by omega)) else (if h : i < 24812 then checkRangeFast_sound m5i_vst_chk_213 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_214 (by omega) (by omega))))
                else
                  (if h : i < 25429 then (if h : i < 25196 then (if h : i < 25075 then checkRangeFast_sound m5i_vst_chk_215 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_216 (by omega) (by omega)) else (if h : i < 25310 then checkRangeFast_sound m5i_vst_chk_217 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_218 (by omega) (by omega))) else (if h : i < 25705 then (if h : i < 25565 then checkRangeFast_sound m5i_vst_chk_219 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_220 (by omega) (by omega)) else (if h : i < 25833 then checkRangeFast_sound m5i_vst_chk_221 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_222 (by omega) (by omega))))
              else
                if h : i < 26834 then
                  (if h : i < 26320 then (if h : i < 26078 then checkRangeFast_sound m5i_vst_chk_223 (by omega) (by omega) else (if h : i < 26196 then checkRangeFast_sound m5i_vst_chk_224 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_225 (by omega) (by omega))) else (if h : i < 26577 then (if h : i < 26441 then checkRangeFast_sound m5i_vst_chk_226 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_227 (by omega) (by omega)) else (if h : i < 26725 then checkRangeFast_sound m5i_vst_chk_228 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_229 (by omega) (by omega))))
                else
                  (if h : i < 27329 then (if h : i < 27069 then (if h : i < 26934 then checkRangeFast_sound m5i_vst_chk_230 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_231 (by omega) (by omega)) else (if h : i < 27201 then checkRangeFast_sound m5i_vst_chk_232 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_233 (by omega) (by omega))) else (if h : i < 27568 then (if h : i < 27435 then checkRangeFast_sound m5i_vst_chk_234 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_235 (by omega) (by omega)) else (if h : i < 27697 then checkRangeFast_sound m5i_vst_chk_236 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_237 (by omega) (by omega))))
      else
        if h : i < 41722 then
          if h : i < 35596 then
            if h : i < 32188 then
              if h : i < 29798 then
                if h : i < 28761 then
                  (if h : i < 28202 then (if h : i < 27961 then checkRangeFast_sound m5i_vst_chk_238 (by omega) (by omega) else (if h : i < 28081 then checkRangeFast_sound m5i_vst_chk_239 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_240 (by omega) (by omega))) else (if h : i < 28456 then (if h : i < 28326 then checkRangeFast_sound m5i_vst_chk_241 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_242 (by omega) (by omega)) else (if h : i < 28608 then checkRangeFast_sound m5i_vst_chk_243 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_244 (by omega) (by omega))))
                else
                  (if h : i < 29150 then (if h : i < 28881 then checkRangeFast_sound m5i_vst_chk_245 (by omega) (by omega) else (if h : i < 29011 then checkRangeFast_sound m5i_vst_chk_246 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_247 (by omega) (by omega))) else (if h : i < 29444 then (if h : i < 29300 then checkRangeFast_sound m5i_vst_chk_248 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_249 (by omega) (by omega)) else (if h : i < 29635 then checkRangeFast_sound m5i_vst_chk_250 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_251 (by omega) (by omega))))
              else
                if h : i < 30901 then
                  (if h : i < 30275 then (if h : i < 29972 then checkRangeFast_sound m5i_vst_chk_252 (by omega) (by omega) else (if h : i < 30114 then checkRangeFast_sound m5i_vst_chk_253 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_254 (by omega) (by omega))) else (if h : i < 30581 then (if h : i < 30437 then checkRangeFast_sound m5i_vst_chk_255 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_256 (by omega) (by omega)) else (if h : i < 30738 then checkRangeFast_sound m5i_vst_chk_257 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_258 (by omega) (by omega))))
                else
                  (if h : i < 31538 then (if h : i < 31218 then (if h : i < 31052 then checkRangeFast_sound m5i_vst_chk_259 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_260 (by omega) (by omega)) else (if h : i < 31391 then checkRangeFast_sound m5i_vst_chk_261 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_262 (by omega) (by omega))) else (if h : i < 31864 then (if h : i < 31724 then checkRangeFast_sound m5i_vst_chk_263 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_264 (by omega) (by omega)) else (if h : i < 31983 then checkRangeFast_sound m5i_vst_chk_265 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_266 (by omega) (by omega))))
            else
              if h : i < 34348 then
                if h : i < 33294 then
                  (if h : i < 32652 then (if h : i < 32321 then checkRangeFast_sound m5i_vst_chk_267 (by omega) (by omega) else (if h : i < 32494 then checkRangeFast_sound m5i_vst_chk_268 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_269 (by omega) (by omega))) else (if h : i < 32964 then (if h : i < 32821 then checkRangeFast_sound m5i_vst_chk_270 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_271 (by omega) (by omega)) else (if h : i < 33154 then checkRangeFast_sound m5i_vst_chk_272 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_273 (by omega) (by omega))))
                else
                  (if h : i < 33973 then (if h : i < 33822 then (if h : i < 33445 then checkRangeFast_sound m5i_vst_chk_274 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_275 (by omega) (by omega)) else (if h : i < 33898 then checkRangeFast_sound m5i_vst_chk_276 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_277 (by omega) (by omega))) else (if h : i < 34154 then (if h : i < 34074 then checkRangeFast_sound m5i_vst_chk_278 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_279 (by omega) (by omega)) else (if h : i < 34237 then checkRangeFast_sound m5i_vst_chk_280 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_281 (by omega) (by omega))))
              else
                if h : i < 34914 then
                  (if h : i < 34635 then (if h : i < 34439 then checkRangeFast_sound m5i_vst_chk_282 (by omega) (by omega) else (if h : i < 34559 then checkRangeFast_sound m5i_vst_chk_283 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_284 (by omega) (by omega))) else (if h : i < 34754 then (if h : i < 34700 then checkRangeFast_sound m5i_vst_chk_285 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_286 (by omega) (by omega)) else (if h : i < 34863 then checkRangeFast_sound m5i_vst_chk_287 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_288 (by omega) (by omega))))
                else
                  (if h : i < 35201 then (if h : i < 35078 then (if h : i < 34999 then checkRangeFast_sound m5i_vst_chk_289 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_290 (by omega) (by omega)) else (if h : i < 35133 then checkRangeFast_sound m5i_vst_chk_291 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_292 (by omega) (by omega))) else (if h : i < 35408 then (if h : i < 35300 then checkRangeFast_sound m5i_vst_chk_293 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_294 (by omega) (by omega)) else (if h : i < 35513 then checkRangeFast_sound m5i_vst_chk_295 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_296 (by omega) (by omega))))
          else
            if h : i < 38448 then
              if h : i < 36884 then
                if h : i < 36151 then
                  (if h : i < 35823 then (if h : i < 35667 then checkRangeFast_sound m5i_vst_chk_297 (by omega) (by omega) else (if h : i < 35750 then checkRangeFast_sound m5i_vst_chk_298 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_299 (by omega) (by omega))) else (if h : i < 35996 then (if h : i < 35898 then checkRangeFast_sound m5i_vst_chk_300 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_301 (by omega) (by omega)) else (if h : i < 36064 then checkRangeFast_sound m5i_vst_chk_302 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_303 (by omega) (by omega))))
                else
                  (if h : i < 36554 then (if h : i < 36360 then (if h : i < 36248 then checkRangeFast_sound m5i_vst_chk_304 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_305 (by omega) (by omega)) else (if h : i < 36468 then checkRangeFast_sound m5i_vst_chk_306 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_307 (by omega) (by omega))) else (if h : i < 36707 then (if h : i < 36630 then checkRangeFast_sound m5i_vst_chk_308 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_309 (by omega) (by omega)) else (if h : i < 36790 then checkRangeFast_sound m5i_vst_chk_310 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_311 (by omega) (by omega))))
              else
                if h : i < 37596 then
                  (if h : i < 37197 then (if h : i < 36978 then checkRangeFast_sound m5i_vst_chk_312 (by omega) (by omega) else (if h : i < 37070 then checkRangeFast_sound m5i_vst_chk_313 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_314 (by omega) (by omega))) else (if h : i < 37431 then (if h : i < 37322 then checkRangeFast_sound m5i_vst_chk_315 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_316 (by omega) (by omega)) else (if h : i < 37525 then checkRangeFast_sound m5i_vst_chk_317 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_318 (by omega) (by omega))))
                else
                  (if h : i < 37976 then (if h : i < 37739 then (if h : i < 37674 then checkRangeFast_sound m5i_vst_chk_319 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_320 (by omega) (by omega)) else (if h : i < 37863 then checkRangeFast_sound m5i_vst_chk_321 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_322 (by omega) (by omega))) else (if h : i < 38201 then (if h : i < 38073 then checkRangeFast_sound m5i_vst_chk_323 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_324 (by omega) (by omega)) else (if h : i < 38327 then checkRangeFast_sound m5i_vst_chk_325 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_326 (by omega) (by omega))))
            else
              if h : i < 40024 then
                if h : i < 39117 then
                  (if h : i < 38781 then (if h : i < 38588 then checkRangeFast_sound m5i_vst_chk_327 (by omega) (by omega) else (if h : i < 38694 then checkRangeFast_sound m5i_vst_chk_328 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_329 (by omega) (by omega))) else (if h : i < 38939 then (if h : i < 38865 then checkRangeFast_sound m5i_vst_chk_330 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_331 (by omega) (by omega)) else (if h : i < 39027 then checkRangeFast_sound m5i_vst_chk_332 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_333 (by omega) (by omega))))
                else
                  (if h : i < 39547 then (if h : i < 39334 then (if h : i < 39214 then checkRangeFast_sound m5i_vst_chk_334 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_335 (by omega) (by omega)) else (if h : i < 39446 then checkRangeFast_sound m5i_vst_chk_336 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_337 (by omega) (by omega))) else (if h : i < 39757 then (if h : i < 39647 then checkRangeFast_sound m5i_vst_chk_338 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_339 (by omega) (by omega)) else (if h : i < 39884 then checkRangeFast_sound m5i_vst_chk_340 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_341 (by omega) (by omega))))
              else
                if h : i < 40811 then
                  (if h : i < 40370 then (if h : i < 40149 then checkRangeFast_sound m5i_vst_chk_342 (by omega) (by omega) else (if h : i < 40262 then checkRangeFast_sound m5i_vst_chk_343 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_344 (by omega) (by omega))) else (if h : i < 40601 then (if h : i < 40503 then checkRangeFast_sound m5i_vst_chk_345 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_346 (by omega) (by omega)) else (if h : i < 40716 then checkRangeFast_sound m5i_vst_chk_347 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_348 (by omega) (by omega))))
                else
                  (if h : i < 41219 then (if h : i < 41006 then (if h : i < 40900 then checkRangeFast_sound m5i_vst_chk_349 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_350 (by omega) (by omega)) else (if h : i < 41108 then checkRangeFast_sound m5i_vst_chk_351 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_352 (by omega) (by omega))) else (if h : i < 41450 then (if h : i < 41333 then checkRangeFast_sound m5i_vst_chk_353 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_354 (by omega) (by omega)) else (if h : i < 41586 then checkRangeFast_sound m5i_vst_chk_355 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_356 (by omega) (by omega))))
        else
          if h : i < 49045 then
            if h : i < 45252 then
              if h : i < 43374 then
                if h : i < 42627 then
                  (if h : i < 42140 then (if h : i < 41858 then checkRangeFast_sound m5i_vst_chk_357 (by omega) (by omega) else (if h : i < 41994 then checkRangeFast_sound m5i_vst_chk_358 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_359 (by omega) (by omega))) else (if h : i < 42395 then (if h : i < 42248 then checkRangeFast_sound m5i_vst_chk_360 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_361 (by omega) (by omega)) else (if h : i < 42510 then checkRangeFast_sound m5i_vst_chk_362 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_363 (by omega) (by omega))))
                else
                  (if h : i < 42953 then (if h : i < 42748 then checkRangeFast_sound m5i_vst_chk_364 (by omega) (by omega) else (if h : i < 42862 then checkRangeFast_sound m5i_vst_chk_365 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_366 (by omega) (by omega))) else (if h : i < 43171 then (if h : i < 43054 then checkRangeFast_sound m5i_vst_chk_367 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_368 (by omega) (by omega)) else (if h : i < 43277 then checkRangeFast_sound m5i_vst_chk_369 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_370 (by omega) (by omega))))
              else
                if h : i < 44226 then
                  (if h : i < 43729 then (if h : i < 43495 then checkRangeFast_sound m5i_vst_chk_371 (by omega) (by omega) else (if h : i < 43619 then checkRangeFast_sound m5i_vst_chk_372 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_373 (by omega) (by omega))) else (if h : i < 43972 then (if h : i < 43862 then checkRangeFast_sound m5i_vst_chk_374 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_375 (by omega) (by omega)) else (if h : i < 44091 then checkRangeFast_sound m5i_vst_chk_376 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_377 (by omega) (by omega))))
                else
                  (if h : i < 44748 then (if h : i < 44478 then (if h : i < 44361 then checkRangeFast_sound m5i_vst_chk_378 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_379 (by omega) (by omega)) else (if h : i < 44612 then checkRangeFast_sound m5i_vst_chk_380 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_381 (by omega) (by omega))) else (if h : i < 45016 then (if h : i < 44875 then checkRangeFast_sound m5i_vst_chk_382 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_383 (by omega) (by omega)) else (if h : i < 45118 then checkRangeFast_sound m5i_vst_chk_384 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_385 (by omega) (by omega))))
            else
              if h : i < 47151 then
                if h : i < 46114 then
                  (if h : i < 45639 then (if h : i < 45398 then checkRangeFast_sound m5i_vst_chk_386 (by omega) (by omega) else (if h : i < 45524 then checkRangeFast_sound m5i_vst_chk_387 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_388 (by omega) (by omega))) else (if h : i < 45874 then (if h : i < 45759 then checkRangeFast_sound m5i_vst_chk_389 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_390 (by omega) (by omega)) else (if h : i < 45992 then checkRangeFast_sound m5i_vst_chk_391 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_392 (by omega) (by omega))))
                else
                  (if h : i < 46580 then (if h : i < 46357 then (if h : i < 46223 then checkRangeFast_sound m5i_vst_chk_393 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_394 (by omega) (by omega)) else (if h : i < 46480 then checkRangeFast_sound m5i_vst_chk_395 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_396 (by omega) (by omega))) else (if h : i < 46870 then (if h : i < 46730 then checkRangeFast_sound m5i_vst_chk_397 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_398 (by omega) (by omega)) else (if h : i < 47017 then checkRangeFast_sound m5i_vst_chk_399 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_400 (by omega) (by omega))))
              else
                if h : i < 48077 then
                  (if h : i < 47567 then (if h : i < 47298 then checkRangeFast_sound m5i_vst_chk_401 (by omega) (by omega) else (if h : i < 47425 then checkRangeFast_sound m5i_vst_chk_402 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_403 (by omega) (by omega))) else (if h : i < 47828 then (if h : i < 47689 then checkRangeFast_sound m5i_vst_chk_404 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_405 (by omega) (by omega)) else (if h : i < 47955 then checkRangeFast_sound m5i_vst_chk_406 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_407 (by omega) (by omega))))
                else
                  (if h : i < 48580 then (if h : i < 48319 then (if h : i < 48203 then checkRangeFast_sound m5i_vst_chk_408 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_409 (by omega) (by omega)) else (if h : i < 48452 then checkRangeFast_sound m5i_vst_chk_410 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_411 (by omega) (by omega))) else (if h : i < 48825 then (if h : i < 48695 then checkRangeFast_sound m5i_vst_chk_412 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_413 (by omega) (by omega)) else (if h : i < 48933 then checkRangeFast_sound m5i_vst_chk_414 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_415 (by omega) (by omega))))
          else
            if h : i < 52857 then
              if h : i < 50981 then
                if h : i < 49898 then
                  (if h : i < 49399 then (if h : i < 49156 then checkRangeFast_sound m5i_vst_chk_416 (by omega) (by omega) else (if h : i < 49288 then checkRangeFast_sound m5i_vst_chk_417 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_418 (by omega) (by omega))) else (if h : i < 49663 then (if h : i < 49537 then checkRangeFast_sound m5i_vst_chk_419 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_420 (by omega) (by omega)) else (if h : i < 49763 then checkRangeFast_sound m5i_vst_chk_421 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_422 (by omega) (by omega))))
                else
                  (if h : i < 50439 then (if h : i < 50173 then (if h : i < 50032 then checkRangeFast_sound m5i_vst_chk_423 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_424 (by omega) (by omega)) else (if h : i < 50295 then checkRangeFast_sound m5i_vst_chk_425 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_426 (by omega) (by omega))) else (if h : i < 50708 then (if h : i < 50575 then checkRangeFast_sound m5i_vst_chk_427 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_428 (by omega) (by omega)) else (if h : i < 50859 then checkRangeFast_sound m5i_vst_chk_429 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_430 (by omega) (by omega))))
              else
                if h : i < 51891 then
                  (if h : i < 51337 then (if h : i < 51072 then checkRangeFast_sound m5i_vst_chk_431 (by omega) (by omega) else (if h : i < 51207 then checkRangeFast_sound m5i_vst_chk_432 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_433 (by omega) (by omega))) else (if h : i < 51640 then (if h : i < 51513 then checkRangeFast_sound m5i_vst_chk_434 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_435 (by omega) (by omega)) else (if h : i < 51761 then checkRangeFast_sound m5i_vst_chk_436 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_437 (by omega) (by omega))))
                else
                  (if h : i < 52337 then (if h : i < 52114 then (if h : i < 51997 then checkRangeFast_sound m5i_vst_chk_438 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_439 (by omega) (by omega)) else (if h : i < 52236 then checkRangeFast_sound m5i_vst_chk_440 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_441 (by omega) (by omega))) else (if h : i < 52588 then (if h : i < 52463 then checkRangeFast_sound m5i_vst_chk_442 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_443 (by omega) (by omega)) else (if h : i < 52701 then checkRangeFast_sound m5i_vst_chk_444 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_445 (by omega) (by omega))))
            else
              if h : i < 54823 then
                if h : i < 53816 then
                  (if h : i < 53272 then (if h : i < 52987 then checkRangeFast_sound m5i_vst_chk_446 (by omega) (by omega) else (if h : i < 53101 then checkRangeFast_sound m5i_vst_chk_447 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_448 (by omega) (by omega))) else (if h : i < 53542 then (if h : i < 53405 then checkRangeFast_sound m5i_vst_chk_449 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_450 (by omega) (by omega)) else (if h : i < 53690 then checkRangeFast_sound m5i_vst_chk_451 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_452 (by omega) (by omega))))
                else
                  (if h : i < 54357 then (if h : i < 54090 then (if h : i < 53984 then checkRangeFast_sound m5i_vst_chk_453 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_454 (by omega) (by omega)) else (if h : i < 54252 then checkRangeFast_sound m5i_vst_chk_455 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_456 (by omega) (by omega))) else (if h : i < 54556 then (if h : i < 54443 then checkRangeFast_sound m5i_vst_chk_457 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_458 (by omega) (by omega)) else (if h : i < 54698 then checkRangeFast_sound m5i_vst_chk_459 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_460 (by omega) (by omega))))
              else
                if h : i < 55707 then
                  (if h : i < 55220 then (if h : i < 54956 then checkRangeFast_sound m5i_vst_chk_461 (by omega) (by omega) else (if h : i < 55076 then checkRangeFast_sound m5i_vst_chk_462 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_463 (by omega) (by omega))) else (if h : i < 55471 then (if h : i < 55328 then checkRangeFast_sound m5i_vst_chk_464 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_465 (by omega) (by omega)) else (if h : i < 55592 then checkRangeFast_sound m5i_vst_chk_466 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_467 (by omega) (by omega))))
                else
                  (if h : i < 56180 then (if h : i < 55935 then (if h : i < 55823 then checkRangeFast_sound m5i_vst_chk_468 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_469 (by omega) (by omega)) else (if h : i < 56073 then checkRangeFast_sound m5i_vst_chk_470 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_471 (by omega) (by omega))) else (if h : i < 56475 then (if h : i < 56319 then checkRangeFast_sound m5i_vst_chk_472 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_473 (by omega) (by omega)) else (if h : i < 56599 then checkRangeFast_sound m5i_vst_chk_474 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_475 (by omega) (by omega))))
    else
      if h : i < 88521 then
        if h : i < 72740 then
          if h : i < 64655 then
            if h : i < 60688 then
              if h : i < 58639 then
                if h : i < 57695 then
                  (if h : i < 57140 then (if h : i < 56885 then checkRangeFast_sound m5i_vst_chk_476 (by omega) (by omega) else (if h : i < 57008 then checkRangeFast_sound m5i_vst_chk_477 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_478 (by omega) (by omega))) else (if h : i < 57412 then (if h : i < 57286 then checkRangeFast_sound m5i_vst_chk_479 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_480 (by omega) (by omega)) else (if h : i < 57572 then checkRangeFast_sound m5i_vst_chk_481 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_482 (by omega) (by omega))))
                else
                  (if h : i < 58100 then (if h : i < 57827 then checkRangeFast_sound m5i_vst_chk_483 (by omega) (by omega) else (if h : i < 57956 then checkRangeFast_sound m5i_vst_chk_484 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_485 (by omega) (by omega))) else (if h : i < 58381 then (if h : i < 58241 then checkRangeFast_sound m5i_vst_chk_486 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_487 (by omega) (by omega)) else (if h : i < 58512 then checkRangeFast_sound m5i_vst_chk_488 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_489 (by omega) (by omega))))
              else
                if h : i < 59552 then
                  (if h : i < 59012 then (if h : i < 58768 then checkRangeFast_sound m5i_vst_chk_490 (by omega) (by omega) else (if h : i < 58875 then checkRangeFast_sound m5i_vst_chk_491 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_492 (by omega) (by omega))) else (if h : i < 59292 then (if h : i < 59147 then checkRangeFast_sound m5i_vst_chk_493 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_494 (by omega) (by omega)) else (if h : i < 59425 then checkRangeFast_sound m5i_vst_chk_495 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_496 (by omega) (by omega))))
                else
                  (if h : i < 60142 then (if h : i < 59864 then (if h : i < 59726 then checkRangeFast_sound m5i_vst_chk_497 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_498 (by omega) (by omega)) else (if h : i < 60000 then checkRangeFast_sound m5i_vst_chk_499 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_500 (by omega) (by omega))) else (if h : i < 60396 then (if h : i < 60244 then checkRangeFast_sound m5i_vst_chk_501 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_502 (by omega) (by omega)) else (if h : i < 60537 then checkRangeFast_sound m5i_vst_chk_503 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_504 (by omega) (by omega))))
            else
              if h : i < 62616 then
                if h : i < 61622 then
                  (if h : i < 61090 then (if h : i < 60837 then checkRangeFast_sound m5i_vst_chk_505 (by omega) (by omega) else (if h : i < 60974 then checkRangeFast_sound m5i_vst_chk_506 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_507 (by omega) (by omega))) else (if h : i < 61363 then (if h : i < 61223 then checkRangeFast_sound m5i_vst_chk_508 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_509 (by omega) (by omega)) else (if h : i < 61486 then checkRangeFast_sound m5i_vst_chk_510 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_511 (by omega) (by omega))))
                else
                  (if h : i < 62070 then (if h : i < 61846 then (if h : i < 61714 then checkRangeFast_sound m5i_vst_chk_512 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_513 (by omega) (by omega)) else (if h : i < 61950 then checkRangeFast_sound m5i_vst_chk_514 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_515 (by omega) (by omega))) else (if h : i < 62344 then (if h : i < 62212 then checkRangeFast_sound m5i_vst_chk_516 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_517 (by omega) (by omega)) else (if h : i < 62495 then checkRangeFast_sound m5i_vst_chk_518 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_519 (by omega) (by omega))))
              else
                if h : i < 63609 then
                  (if h : i < 63065 then (if h : i < 62757 then checkRangeFast_sound m5i_vst_chk_520 (by omega) (by omega) else (if h : i < 62921 then checkRangeFast_sound m5i_vst_chk_521 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_522 (by omega) (by omega))) else (if h : i < 63341 then (if h : i < 63195 then checkRangeFast_sound m5i_vst_chk_523 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_524 (by omega) (by omega)) else (if h : i < 63458 then checkRangeFast_sound m5i_vst_chk_525 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_526 (by omega) (by omega))))
                else
                  (if h : i < 64171 then (if h : i < 63893 then (if h : i < 63726 then checkRangeFast_sound m5i_vst_chk_527 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_528 (by omega) (by omega)) else (if h : i < 64034 then checkRangeFast_sound m5i_vst_chk_529 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_530 (by omega) (by omega))) else (if h : i < 64419 then (if h : i < 64292 then checkRangeFast_sound m5i_vst_chk_531 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_532 (by omega) (by omega)) else (if h : i < 64553 then checkRangeFast_sound m5i_vst_chk_533 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_534 (by omega) (by omega))))
          else
            if h : i < 68647 then
              if h : i < 66633 then
                if h : i < 65553 then
                  (if h : i < 65035 then (if h : i < 64779 then checkRangeFast_sound m5i_vst_chk_535 (by omega) (by omega) else (if h : i < 64913 then checkRangeFast_sound m5i_vst_chk_536 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_537 (by omega) (by omega))) else (if h : i < 65299 then (if h : i < 65170 then checkRangeFast_sound m5i_vst_chk_538 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_539 (by omega) (by omega)) else (if h : i < 65421 then checkRangeFast_sound m5i_vst_chk_540 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_541 (by omega) (by omega))))
                else
                  (if h : i < 66068 then (if h : i < 65824 then (if h : i < 65697 then checkRangeFast_sound m5i_vst_chk_542 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_543 (by omega) (by omega)) else (if h : i < 65922 then checkRangeFast_sound m5i_vst_chk_544 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_545 (by omega) (by omega))) else (if h : i < 66350 then (if h : i < 66200 then checkRangeFast_sound m5i_vst_chk_546 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_547 (by omega) (by omega)) else (if h : i < 66480 then checkRangeFast_sound m5i_vst_chk_548 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_549 (by omega) (by omega))))
              else
                if h : i < 67579 then
                  (if h : i < 67048 then (if h : i < 66779 then checkRangeFast_sound m5i_vst_chk_550 (by omega) (by omega) else (if h : i < 66915 then checkRangeFast_sound m5i_vst_chk_551 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_552 (by omega) (by omega))) else (if h : i < 67337 then (if h : i < 67187 then checkRangeFast_sound m5i_vst_chk_553 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_554 (by omega) (by omega)) else (if h : i < 67451 then checkRangeFast_sound m5i_vst_chk_555 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_556 (by omega) (by omega))))
                else
                  (if h : i < 68138 then (if h : i < 67853 then (if h : i < 67719 then checkRangeFast_sound m5i_vst_chk_557 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_558 (by omega) (by omega)) else (if h : i < 67995 then checkRangeFast_sound m5i_vst_chk_559 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_560 (by omega) (by omega))) else (if h : i < 68389 then (if h : i < 68254 then checkRangeFast_sound m5i_vst_chk_561 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_562 (by omega) (by omega)) else (if h : i < 68525 then checkRangeFast_sound m5i_vst_chk_563 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_564 (by omega) (by omega))))
            else
              if h : i < 70676 then
                if h : i < 69576 then
                  (if h : i < 69048 then (if h : i < 68774 then checkRangeFast_sound m5i_vst_chk_565 (by omega) (by omega) else (if h : i < 68907 then checkRangeFast_sound m5i_vst_chk_566 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_567 (by omega) (by omega))) else (if h : i < 69313 then (if h : i < 69175 then checkRangeFast_sound m5i_vst_chk_568 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_569 (by omega) (by omega)) else (if h : i < 69452 then checkRangeFast_sound m5i_vst_chk_570 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_571 (by omega) (by omega))))
                else
                  (if h : i < 70113 then (if h : i < 69862 then (if h : i < 69722 then checkRangeFast_sound m5i_vst_chk_572 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_573 (by omega) (by omega)) else (if h : i < 69985 then checkRangeFast_sound m5i_vst_chk_574 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_575 (by omega) (by omega))) else (if h : i < 70415 then (if h : i < 70273 then checkRangeFast_sound m5i_vst_chk_576 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_577 (by omega) (by omega)) else (if h : i < 70561 then checkRangeFast_sound m5i_vst_chk_578 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_579 (by omega) (by omega))))
              else
                if h : i < 71620 then
                  (if h : i < 71074 then (if h : i < 70811 then checkRangeFast_sound m5i_vst_chk_580 (by omega) (by omega) else (if h : i < 70948 then checkRangeFast_sound m5i_vst_chk_581 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_582 (by omega) (by omega))) else (if h : i < 71349 then (if h : i < 71207 then checkRangeFast_sound m5i_vst_chk_583 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_584 (by omega) (by omega)) else (if h : i < 71485 then checkRangeFast_sound m5i_vst_chk_585 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_586 (by omega) (by omega))))
                else
                  (if h : i < 72179 then (if h : i < 71908 then (if h : i < 71750 then checkRangeFast_sound m5i_vst_chk_587 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_588 (by omega) (by omega)) else (if h : i < 72057 then checkRangeFast_sound m5i_vst_chk_589 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_590 (by omega) (by omega))) else (if h : i < 72447 then (if h : i < 72323 then checkRangeFast_sound m5i_vst_chk_591 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_592 (by omega) (by omega)) else (if h : i < 72586 then checkRangeFast_sound m5i_vst_chk_593 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_594 (by omega) (by omega))))
        else
          if h : i < 80907 then
            if h : i < 77109 then
              if h : i < 74824 then
                if h : i < 73791 then
                  (if h : i < 73217 then (if h : i < 72890 then checkRangeFast_sound m5i_vst_chk_595 (by omega) (by omega) else (if h : i < 73060 then checkRangeFast_sound m5i_vst_chk_596 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_597 (by omega) (by omega))) else (if h : i < 73511 then (if h : i < 73370 then checkRangeFast_sound m5i_vst_chk_598 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_599 (by omega) (by omega)) else (if h : i < 73651 then checkRangeFast_sound m5i_vst_chk_600 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_601 (by omega) (by omega))))
                else
                  (if h : i < 74209 then (if h : i < 73925 then checkRangeFast_sound m5i_vst_chk_602 (by omega) (by omega) else (if h : i < 74068 then checkRangeFast_sound m5i_vst_chk_603 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_604 (by omega) (by omega))) else (if h : i < 74515 then (if h : i < 74377 then checkRangeFast_sound m5i_vst_chk_605 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_606 (by omega) (by omega)) else (if h : i < 74670 then checkRangeFast_sound m5i_vst_chk_607 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_608 (by omega) (by omega))))
              else
                if h : i < 75992 then
                  (if h : i < 75324 then (if h : i < 74964 then checkRangeFast_sound m5i_vst_chk_609 (by omega) (by omega) else (if h : i < 75132 then checkRangeFast_sound m5i_vst_chk_610 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_611 (by omega) (by omega))) else (if h : i < 75716 then (if h : i < 75546 then checkRangeFast_sound m5i_vst_chk_612 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_613 (by omega) (by omega)) else (if h : i < 75857 then checkRangeFast_sound m5i_vst_chk_614 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_615 (by omega) (by omega))))
                else
                  (if h : i < 76557 then (if h : i < 76306 then (if h : i < 76143 then checkRangeFast_sound m5i_vst_chk_616 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_617 (by omega) (by omega)) else (if h : i < 76444 then checkRangeFast_sound m5i_vst_chk_618 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_619 (by omega) (by omega))) else (if h : i < 76831 then (if h : i < 76689 then checkRangeFast_sound m5i_vst_chk_620 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_621 (by omega) (by omega)) else (if h : i < 76979 then checkRangeFast_sound m5i_vst_chk_622 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_623 (by omega) (by omega))))
            else
              if h : i < 79046 then
                if h : i < 78041 then
                  (if h : i < 77549 then (if h : i < 77271 then checkRangeFast_sound m5i_vst_chk_624 (by omega) (by omega) else (if h : i < 77402 then checkRangeFast_sound m5i_vst_chk_625 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_626 (by omega) (by omega))) else (if h : i < 77815 then (if h : i < 77669 then checkRangeFast_sound m5i_vst_chk_627 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_628 (by omega) (by omega)) else (if h : i < 77915 then checkRangeFast_sound m5i_vst_chk_629 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_630 (by omega) (by omega))))
                else
                  (if h : i < 78509 then (if h : i < 78261 then (if h : i < 78141 then checkRangeFast_sound m5i_vst_chk_631 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_632 (by omega) (by omega)) else (if h : i < 78364 then checkRangeFast_sound m5i_vst_chk_633 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_634 (by omega) (by omega))) else (if h : i < 78756 then (if h : i < 78611 then checkRangeFast_sound m5i_vst_chk_635 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_636 (by omega) (by omega)) else (if h : i < 78883 then checkRangeFast_sound m5i_vst_chk_637 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_638 (by omega) (by omega))))
              else
                if h : i < 80089 then
                  (if h : i < 79559 then (if h : i < 79153 then checkRangeFast_sound m5i_vst_chk_639 (by omega) (by omega) else (if h : i < 79262 then checkRangeFast_sound m5i_vst_chk_640 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_641 (by omega) (by omega))) else (if h : i < 79860 then (if h : i < 79736 then checkRangeFast_sound m5i_vst_chk_642 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_643 (by omega) (by omega)) else (if h : i < 79958 then checkRangeFast_sound m5i_vst_chk_644 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_645 (by omega) (by omega))))
                else
                  (if h : i < 80518 then (if h : i < 80321 then (if h : i < 80208 then checkRangeFast_sound m5i_vst_chk_646 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_647 (by omega) (by omega)) else (if h : i < 80428 then checkRangeFast_sound m5i_vst_chk_648 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_649 (by omega) (by omega))) else (if h : i < 80724 then (if h : i < 80622 then checkRangeFast_sound m5i_vst_chk_650 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_651 (by omega) (by omega)) else (if h : i < 80824 then checkRangeFast_sound m5i_vst_chk_652 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_653 (by omega) (by omega))))
          else
            if h : i < 84473 then
              if h : i < 82605 then
                if h : i < 81664 then
                  (if h : i < 81237 then (if h : i < 81001 then checkRangeFast_sound m5i_vst_chk_654 (by omega) (by omega) else (if h : i < 81104 then checkRangeFast_sound m5i_vst_chk_655 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_656 (by omega) (by omega))) else (if h : i < 81441 then (if h : i < 81347 then checkRangeFast_sound m5i_vst_chk_657 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_658 (by omega) (by omega)) else (if h : i < 81533 then checkRangeFast_sound m5i_vst_chk_659 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_660 (by omega) (by omega))))
                else
                  (if h : i < 82114 then (if h : i < 81916 then (if h : i < 81802 then checkRangeFast_sound m5i_vst_chk_661 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_662 (by omega) (by omega)) else (if h : i < 82011 then checkRangeFast_sound m5i_vst_chk_663 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_664 (by omega) (by omega))) else (if h : i < 82375 then (if h : i < 82235 then checkRangeFast_sound m5i_vst_chk_665 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_666 (by omega) (by omega)) else (if h : i < 82482 then checkRangeFast_sound m5i_vst_chk_667 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_668 (by omega) (by omega))))
              else
                if h : i < 83424 then
                  (if h : i < 82924 then (if h : i < 82714 then checkRangeFast_sound m5i_vst_chk_669 (by omega) (by omega) else (if h : i < 82829 then checkRangeFast_sound m5i_vst_chk_670 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_671 (by omega) (by omega))) else (if h : i < 83172 then (if h : i < 83038 then checkRangeFast_sound m5i_vst_chk_672 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_673 (by omega) (by omega)) else (if h : i < 83302 then checkRangeFast_sound m5i_vst_chk_674 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_675 (by omega) (by omega))))
                else
                  (if h : i < 83920 then (if h : i < 83676 then (if h : i < 83554 then checkRangeFast_sound m5i_vst_chk_676 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_677 (by omega) (by omega)) else (if h : i < 83808 then checkRangeFast_sound m5i_vst_chk_678 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_679 (by omega) (by omega))) else (if h : i < 84191 then (if h : i < 84054 then checkRangeFast_sound m5i_vst_chk_680 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_681 (by omega) (by omega)) else (if h : i < 84320 then checkRangeFast_sound m5i_vst_chk_682 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_683 (by omega) (by omega))))
            else
              if h : i < 86476 then
                if h : i < 85429 then
                  (if h : i < 84907 then (if h : i < 84613 then checkRangeFast_sound m5i_vst_chk_684 (by omega) (by omega) else (if h : i < 84762 then checkRangeFast_sound m5i_vst_chk_685 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_686 (by omega) (by omega))) else (if h : i < 85180 then (if h : i < 85051 then checkRangeFast_sound m5i_vst_chk_687 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_688 (by omega) (by omega)) else (if h : i < 85295 then checkRangeFast_sound m5i_vst_chk_689 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_690 (by omega) (by omega))))
                else
                  (if h : i < 85921 then (if h : i < 85671 then (if h : i < 85536 then checkRangeFast_sound m5i_vst_chk_691 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_692 (by omega) (by omega)) else (if h : i < 85781 then checkRangeFast_sound m5i_vst_chk_693 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_694 (by omega) (by omega))) else (if h : i < 86202 then (if h : i < 86044 then checkRangeFast_sound m5i_vst_chk_695 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_696 (by omega) (by omega)) else (if h : i < 86347 then checkRangeFast_sound m5i_vst_chk_697 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_698 (by omega) (by omega))))
              else
                if h : i < 87422 then
                  (if h : i < 86889 then (if h : i < 86600 then checkRangeFast_sound m5i_vst_chk_699 (by omega) (by omega) else (if h : i < 86749 then checkRangeFast_sound m5i_vst_chk_700 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_701 (by omega) (by omega))) else (if h : i < 87178 then (if h : i < 87040 then checkRangeFast_sound m5i_vst_chk_702 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_703 (by omega) (by omega)) else (if h : i < 87296 then checkRangeFast_sound m5i_vst_chk_704 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_705 (by omega) (by omega))))
                else
                  (if h : i < 87964 then (if h : i < 87676 then (if h : i < 87559 then checkRangeFast_sound m5i_vst_chk_706 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_707 (by omega) (by omega)) else (if h : i < 87823 then checkRangeFast_sound m5i_vst_chk_708 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_709 (by omega) (by omega))) else (if h : i < 88247 then (if h : i < 88104 then checkRangeFast_sound m5i_vst_chk_710 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_711 (by omega) (by omega)) else (if h : i < 88399 then checkRangeFast_sound m5i_vst_chk_712 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_713 (by omega) (by omega))))
      else
        if h : i < 105551 then
          if h : i < 96898 then
            if h : i < 92582 then
              if h : i < 90429 then
                if h : i < 89491 then
                  (if h : i < 88937 then (if h : i < 88658 then checkRangeFast_sound m5i_vst_chk_714 (by omega) (by omega) else (if h : i < 88800 then checkRangeFast_sound m5i_vst_chk_715 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_716 (by omega) (by omega))) else (if h : i < 89216 then (if h : i < 89080 then checkRangeFast_sound m5i_vst_chk_717 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_718 (by omega) (by omega)) else (if h : i < 89354 then checkRangeFast_sound m5i_vst_chk_719 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_720 (by omega) (by omega))))
                else
                  (if h : i < 89888 then (if h : i < 89614 then checkRangeFast_sound m5i_vst_chk_721 (by omega) (by omega) else (if h : i < 89746 then checkRangeFast_sound m5i_vst_chk_722 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_723 (by omega) (by omega))) else (if h : i < 90151 then (if h : i < 90023 then checkRangeFast_sound m5i_vst_chk_724 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_725 (by omega) (by omega)) else (if h : i < 90289 then checkRangeFast_sound m5i_vst_chk_726 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_727 (by omega) (by omega))))
              else
                if h : i < 91462 then
                  (if h : i < 90868 then (if h : i < 90575 then checkRangeFast_sound m5i_vst_chk_728 (by omega) (by omega) else (if h : i < 90723 then checkRangeFast_sound m5i_vst_chk_729 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_730 (by omega) (by omega))) else (if h : i < 91154 then (if h : i < 91013 then checkRangeFast_sound m5i_vst_chk_731 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_732 (by omega) (by omega)) else (if h : i < 91316 then checkRangeFast_sound m5i_vst_chk_733 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_734 (by omega) (by omega))))
                else
                  (if h : i < 92042 then (if h : i < 91749 then (if h : i < 91608 then checkRangeFast_sound m5i_vst_chk_735 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_736 (by omega) (by omega)) else (if h : i < 91906 then checkRangeFast_sound m5i_vst_chk_737 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_738 (by omega) (by omega))) else (if h : i < 92301 then (if h : i < 92176 then checkRangeFast_sound m5i_vst_chk_739 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_740 (by omega) (by omega)) else (if h : i < 92457 then checkRangeFast_sound m5i_vst_chk_741 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_742 (by omega) (by omega))))
            else
              if h : i < 94752 then
                if h : i < 93603 then
                  (if h : i < 93014 then (if h : i < 92722 then checkRangeFast_sound m5i_vst_chk_743 (by omega) (by omega) else (if h : i < 92862 then checkRangeFast_sound m5i_vst_chk_744 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_745 (by omega) (by omega))) else (if h : i < 93296 then (if h : i < 93168 then checkRangeFast_sound m5i_vst_chk_746 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_747 (by omega) (by omega)) else (if h : i < 93453 then checkRangeFast_sound m5i_vst_chk_748 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_749 (by omega) (by omega))))
                else
                  (if h : i < 94166 then (if h : i < 93868 then (if h : i < 93735 then checkRangeFast_sound m5i_vst_chk_750 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_751 (by omega) (by omega)) else (if h : i < 94023 then checkRangeFast_sound m5i_vst_chk_752 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_753 (by omega) (by omega))) else (if h : i < 94440 then (if h : i < 94295 then checkRangeFast_sound m5i_vst_chk_754 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_755 (by omega) (by omega)) else (if h : i < 94603 then checkRangeFast_sound m5i_vst_chk_756 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_757 (by omega) (by omega))))
              else
                if h : i < 95752 then
                  (if h : i < 95172 then (if h : i < 94890 then checkRangeFast_sound m5i_vst_chk_758 (by omega) (by omega) else (if h : i < 95027 then checkRangeFast_sound m5i_vst_chk_759 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_760 (by omega) (by omega))) else (if h : i < 95470 then (if h : i < 95321 then checkRangeFast_sound m5i_vst_chk_761 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_762 (by omega) (by omega)) else (if h : i < 95609 then checkRangeFast_sound m5i_vst_chk_763 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_764 (by omega) (by omega))))
                else
                  (if h : i < 96331 then (if h : i < 96013 then (if h : i < 95893 then checkRangeFast_sound m5i_vst_chk_765 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_766 (by omega) (by omega)) else (if h : i < 96185 then checkRangeFast_sound m5i_vst_chk_767 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_768 (by omega) (by omega))) else (if h : i < 96592 then (if h : i < 96463 then checkRangeFast_sound m5i_vst_chk_769 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_770 (by omega) (by omega)) else (if h : i < 96746 then checkRangeFast_sound m5i_vst_chk_771 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_772 (by omega) (by omega))))
          else
            if h : i < 101213 then
              if h : i < 99063 then
                if h : i < 97896 then
                  (if h : i < 97324 then (if h : i < 97035 then checkRangeFast_sound m5i_vst_chk_773 (by omega) (by omega) else (if h : i < 97192 then checkRangeFast_sound m5i_vst_chk_774 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_775 (by omega) (by omega))) else (if h : i < 97595 then (if h : i < 97458 then checkRangeFast_sound m5i_vst_chk_776 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_777 (by omega) (by omega)) else (if h : i < 97759 then checkRangeFast_sound m5i_vst_chk_778 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_779 (by omega) (by omega))))
                else
                  (if h : i < 98475 then (if h : i < 98184 then (if h : i < 98048 then checkRangeFast_sound m5i_vst_chk_780 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_781 (by omega) (by omega)) else (if h : i < 98320 then checkRangeFast_sound m5i_vst_chk_782 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_783 (by omega) (by omega))) else (if h : i < 98761 then (if h : i < 98632 then checkRangeFast_sound m5i_vst_chk_784 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_785 (by omega) (by omega)) else (if h : i < 98912 then checkRangeFast_sound m5i_vst_chk_786 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_787 (by omega) (by omega))))
              else
                if h : i < 100052 then
                  (if h : i < 99491 then (if h : i < 99200 then checkRangeFast_sound m5i_vst_chk_788 (by omega) (by omega) else (if h : i < 99339 then checkRangeFast_sound m5i_vst_chk_789 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_790 (by omega) (by omega))) else (if h : i < 99762 then (if h : i < 99618 then checkRangeFast_sound m5i_vst_chk_791 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_792 (by omega) (by omega)) else (if h : i < 99908 then checkRangeFast_sound m5i_vst_chk_793 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_794 (by omega) (by omega))))
                else
                  (if h : i < 100629 then (if h : i < 100345 then (if h : i < 100192 then checkRangeFast_sound m5i_vst_chk_795 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_796 (by omega) (by omega)) else (if h : i < 100495 then checkRangeFast_sound m5i_vst_chk_797 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_798 (by omega) (by omega))) else (if h : i < 100908 then (if h : i < 100772 then checkRangeFast_sound m5i_vst_chk_799 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_800 (by omega) (by omega)) else (if h : i < 101062 then checkRangeFast_sound m5i_vst_chk_801 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_802 (by omega) (by omega))))
            else
              if h : i < 103378 then
                if h : i < 102233 then
                  (if h : i < 101645 then (if h : i < 101330 then checkRangeFast_sound m5i_vst_chk_803 (by omega) (by omega) else (if h : i < 101509 then checkRangeFast_sound m5i_vst_chk_804 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_805 (by omega) (by omega))) else (if h : i < 101936 then (if h : i < 101785 then checkRangeFast_sound m5i_vst_chk_806 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_807 (by omega) (by omega)) else (if h : i < 102082 then checkRangeFast_sound m5i_vst_chk_808 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_809 (by omega) (by omega))))
                else
                  (if h : i < 102806 then (if h : i < 102520 then (if h : i < 102377 then checkRangeFast_sound m5i_vst_chk_810 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_811 (by omega) (by omega)) else (if h : i < 102667 then checkRangeFast_sound m5i_vst_chk_812 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_813 (by omega) (by omega))) else (if h : i < 103099 then (if h : i < 102965 then checkRangeFast_sound m5i_vst_chk_814 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_815 (by omega) (by omega)) else (if h : i < 103237 then checkRangeFast_sound m5i_vst_chk_816 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_817 (by omega) (by omega))))
              else
                if h : i < 104359 then
                  (if h : i < 103800 then (if h : i < 103518 then checkRangeFast_sound m5i_vst_chk_818 (by omega) (by omega) else (if h : i < 103630 then checkRangeFast_sound m5i_vst_chk_819 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_820 (by omega) (by omega))) else (if h : i < 104068 then (if h : i < 103944 then checkRangeFast_sound m5i_vst_chk_821 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_822 (by omega) (by omega)) else (if h : i < 104214 then checkRangeFast_sound m5i_vst_chk_823 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_824 (by omega) (by omega))))
                else
                  (if h : i < 104976 then (if h : i < 104681 then (if h : i < 104530 then checkRangeFast_sound m5i_vst_chk_825 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_826 (by omega) (by omega)) else (if h : i < 104836 then checkRangeFast_sound m5i_vst_chk_827 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_828 (by omega) (by omega))) else (if h : i < 105259 then (if h : i < 105122 then checkRangeFast_sound m5i_vst_chk_829 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_830 (by omega) (by omega)) else (if h : i < 105404 then checkRangeFast_sound m5i_vst_chk_831 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_832 (by omega) (by omega))))
        else
          if h : i < 114464 then
            if h : i < 109997 then
              if h : i < 107702 then
                if h : i < 106534 then
                  (if h : i < 105983 then (if h : i < 105697 then checkRangeFast_sound m5i_vst_chk_833 (by omega) (by omega) else (if h : i < 105842 then checkRangeFast_sound m5i_vst_chk_834 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_835 (by omega) (by omega))) else (if h : i < 106259 then (if h : i < 106122 then checkRangeFast_sound m5i_vst_chk_836 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_837 (by omega) (by omega)) else (if h : i < 106400 then checkRangeFast_sound m5i_vst_chk_838 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_839 (by omega) (by omega))))
                else
                  (if h : i < 107143 then (if h : i < 106865 then (if h : i < 106711 then checkRangeFast_sound m5i_vst_chk_840 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_841 (by omega) (by omega)) else (if h : i < 107002 then checkRangeFast_sound m5i_vst_chk_842 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_843 (by omega) (by omega))) else (if h : i < 107426 then (if h : i < 107265 then checkRangeFast_sound m5i_vst_chk_844 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_845 (by omega) (by omega)) else (if h : i < 107561 then checkRangeFast_sound m5i_vst_chk_846 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_847 (by omega) (by omega))))
              else
                if h : i < 108758 then
                  (if h : i < 108162 then (if h : i < 107868 then checkRangeFast_sound m5i_vst_chk_848 (by omega) (by omega) else (if h : i < 108013 then checkRangeFast_sound m5i_vst_chk_849 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_850 (by omega) (by omega))) else (if h : i < 108463 then (if h : i < 108316 then checkRangeFast_sound m5i_vst_chk_851 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_852 (by omega) (by omega)) else (if h : i < 108611 then checkRangeFast_sound m5i_vst_chk_853 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_854 (by omega) (by omega))))
                else
                  (if h : i < 109411 then (if h : i < 109087 then (if h : i < 108904 then checkRangeFast_sound m5i_vst_chk_855 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_856 (by omega) (by omega)) else (if h : i < 109272 then checkRangeFast_sound m5i_vst_chk_857 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_858 (by omega) (by omega))) else (if h : i < 109712 then (if h : i < 109569 then checkRangeFast_sound m5i_vst_chk_859 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_860 (by omega) (by omega)) else (if h : i < 109850 then checkRangeFast_sound m5i_vst_chk_861 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_862 (by omega) (by omega))))
            else
              if h : i < 112435 then
                if h : i < 111193 then
                  (if h : i < 110463 then (if h : i < 110165 then checkRangeFast_sound m5i_vst_chk_863 (by omega) (by omega) else (if h : i < 110302 then checkRangeFast_sound m5i_vst_chk_864 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_865 (by omega) (by omega))) else (if h : i < 110780 then (if h : i < 110596 then checkRangeFast_sound m5i_vst_chk_866 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_867 (by omega) (by omega)) else (if h : i < 111011 then checkRangeFast_sound m5i_vst_chk_868 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_869 (by omega) (by omega))))
                else
                  (if h : i < 111842 then (if h : i < 111538 then (if h : i < 111372 then checkRangeFast_sound m5i_vst_chk_870 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_871 (by omega) (by omega)) else (if h : i < 111698 then checkRangeFast_sound m5i_vst_chk_872 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_873 (by omega) (by omega))) else (if h : i < 112148 then (if h : i < 111991 then checkRangeFast_sound m5i_vst_chk_874 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_875 (by omega) (by omega)) else (if h : i < 112312 then checkRangeFast_sound m5i_vst_chk_876 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_877 (by omega) (by omega))))
              else
                if h : i < 113397 then
                  (if h : i < 112857 then (if h : i < 112588 then checkRangeFast_sound m5i_vst_chk_878 (by omega) (by omega) else (if h : i < 112715 then checkRangeFast_sound m5i_vst_chk_879 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_880 (by omega) (by omega))) else (if h : i < 113117 then (if h : i < 112970 then checkRangeFast_sound m5i_vst_chk_881 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_882 (by omega) (by omega)) else (if h : i < 113266 then checkRangeFast_sound m5i_vst_chk_883 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_884 (by omega) (by omega))))
                else
                  (if h : i < 113925 then (if h : i < 113652 then (if h : i < 113548 then checkRangeFast_sound m5i_vst_chk_885 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_886 (by omega) (by omega)) else (if h : i < 113800 then checkRangeFast_sound m5i_vst_chk_887 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_888 (by omega) (by omega))) else (if h : i < 114255 then (if h : i < 114094 then checkRangeFast_sound m5i_vst_chk_889 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_890 (by omega) (by omega)) else (if h : i < 114352 then checkRangeFast_sound m5i_vst_chk_891 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_892 (by omega) (by omega))))
          else
            if h : i < 117817 then
              if h : i < 115965 then
                if h : i < 115086 then
                  (if h : i < 114716 then (if h : i < 114527 then checkRangeFast_sound m5i_vst_chk_893 (by omega) (by omega) else (if h : i < 114616 then checkRangeFast_sound m5i_vst_chk_894 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_895 (by omega) (by omega))) else (if h : i < 114875 then (if h : i < 114782 then checkRangeFast_sound m5i_vst_chk_896 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_897 (by omega) (by omega)) else (if h : i < 114998 then checkRangeFast_sound m5i_vst_chk_898 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_899 (by omega) (by omega))))
                else
                  (if h : i < 115528 then (if h : i < 115317 then (if h : i < 115191 then checkRangeFast_sound m5i_vst_chk_900 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_901 (by omega) (by omega)) else (if h : i < 115432 then checkRangeFast_sound m5i_vst_chk_902 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_903 (by omega) (by omega))) else (if h : i < 115760 then (if h : i < 115650 then checkRangeFast_sound m5i_vst_chk_904 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_905 (by omega) (by omega)) else (if h : i < 115853 then checkRangeFast_sound m5i_vst_chk_906 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_907 (by omega) (by omega))))
              else
                if h : i < 116828 then
                  (if h : i < 116309 then (if h : i < 116082 then checkRangeFast_sound m5i_vst_chk_908 (by omega) (by omega) else (if h : i < 116206 then checkRangeFast_sound m5i_vst_chk_909 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_910 (by omega) (by omega))) else (if h : i < 116582 then (if h : i < 116445 then checkRangeFast_sound m5i_vst_chk_911 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_912 (by omega) (by omega)) else (if h : i < 116717 then checkRangeFast_sound m5i_vst_chk_913 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_914 (by omega) (by omega))))
                else
                  (if h : i < 117302 then (if h : i < 117054 then (if h : i < 116923 then checkRangeFast_sound m5i_vst_chk_915 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_916 (by omega) (by omega)) else (if h : i < 117177 then checkRangeFast_sound m5i_vst_chk_917 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_918 (by omega) (by omega))) else (if h : i < 117549 then (if h : i < 117444 then checkRangeFast_sound m5i_vst_chk_919 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_920 (by omega) (by omega)) else (if h : i < 117670 then checkRangeFast_sound m5i_vst_chk_921 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_922 (by omega) (by omega))))
            else
              if h : i < 119824 then
                if h : i < 118787 then
                  (if h : i < 118242 then (if h : i < 117950 then checkRangeFast_sound m5i_vst_chk_923 (by omega) (by omega) else (if h : i < 118100 then checkRangeFast_sound m5i_vst_chk_924 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_925 (by omega) (by omega))) else (if h : i < 118509 then (if h : i < 118378 then checkRangeFast_sound m5i_vst_chk_926 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_927 (by omega) (by omega)) else (if h : i < 118645 then checkRangeFast_sound m5i_vst_chk_928 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_929 (by omega) (by omega))))
                else
                  (if h : i < 119289 then (if h : i < 119057 then (if h : i < 118919 then checkRangeFast_sound m5i_vst_chk_930 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_931 (by omega) (by omega)) else (if h : i < 119190 then checkRangeFast_sound m5i_vst_chk_932 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_933 (by omega) (by omega))) else (if h : i < 119530 then (if h : i < 119412 then checkRangeFast_sound m5i_vst_chk_934 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_935 (by omega) (by omega)) else (if h : i < 119673 then checkRangeFast_sound m5i_vst_chk_936 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_937 (by omega) (by omega))))
              else
                if h : i < 120749 then
                  (if h : i < 120202 then (if h : i < 119962 then checkRangeFast_sound m5i_vst_chk_938 (by omega) (by omega) else (if h : i < 120106 then checkRangeFast_sound m5i_vst_chk_939 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_940 (by omega) (by omega))) else (if h : i < 120468 then (if h : i < 120337 then checkRangeFast_sound m5i_vst_chk_941 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_942 (by omega) (by omega)) else (if h : i < 120615 then checkRangeFast_sound m5i_vst_chk_943 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_944 (by omega) (by omega))))
                else
                  (if h : i < 121259 then (if h : i < 121003 then (if h : i < 120872 then checkRangeFast_sound m5i_vst_chk_945 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_946 (by omega) (by omega)) else (if h : i < 121135 then checkRangeFast_sound m5i_vst_chk_947 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_948 (by omega) (by omega))) else (if h : i < 121526 then (if h : i < 121401 then checkRangeFast_sound m5i_vst_chk_949 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_950 (by omega) (by omega)) else (if h : i < 121659 then checkRangeFast_sound m5i_vst_chk_951 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_952 (by omega) (by omega))))
  else
    if h : i < 187719 then
      if h : i < 154542 then
        if h : i < 137560 then
          if h : i < 129231 then
            if h : i < 125507 then
              if h : i < 123649 then
                if h : i < 122703 then
                  (if h : i < 122176 then (if h : i < 121921 then checkRangeFast_sound m5i_vst_chk_953 (by omega) (by omega) else (if h : i < 122057 then checkRangeFast_sound m5i_vst_chk_954 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_955 (by omega) (by omega))) else (if h : i < 122423 then (if h : i < 122296 then checkRangeFast_sound m5i_vst_chk_956 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_957 (by omega) (by omega)) else (if h : i < 122564 then checkRangeFast_sound m5i_vst_chk_958 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_959 (by omega) (by omega))))
                else
                  (if h : i < 123093 then (if h : i < 122841 then checkRangeFast_sound m5i_vst_chk_960 (by omega) (by omega) else (if h : i < 122973 then checkRangeFast_sound m5i_vst_chk_961 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_962 (by omega) (by omega))) else (if h : i < 123427 then (if h : i < 123252 then checkRangeFast_sound m5i_vst_chk_963 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_964 (by omega) (by omega)) else (if h : i < 123538 then checkRangeFast_sound m5i_vst_chk_965 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_966 (by omega) (by omega))))
              else
                if h : i < 124555 then
                  (if h : i < 124003 then (if h : i < 123761 then checkRangeFast_sound m5i_vst_chk_967 (by omega) (by omega) else (if h : i < 123892 then checkRangeFast_sound m5i_vst_chk_968 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_969 (by omega) (by omega))) else (if h : i < 124273 then (if h : i < 124139 then checkRangeFast_sound m5i_vst_chk_970 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_971 (by omega) (by omega)) else (if h : i < 124458 then checkRangeFast_sound m5i_vst_chk_972 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_973 (by omega) (by omega))))
                else
                  (if h : i < 125032 then (if h : i < 124827 then (if h : i < 124686 then checkRangeFast_sound m5i_vst_chk_974 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_975 (by omega) (by omega)) else (if h : i < 124951 then checkRangeFast_sound m5i_vst_chk_976 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_977 (by omega) (by omega))) else (if h : i < 125262 then (if h : i < 125130 then checkRangeFast_sound m5i_vst_chk_978 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_979 (by omega) (by omega)) else (if h : i < 125390 then checkRangeFast_sound m5i_vst_chk_980 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_981 (by omega) (by omega))))
            else
              if h : i < 127216 then
                if h : i < 126228 then
                  (if h : i < 125793 then (if h : i < 125597 then checkRangeFast_sound m5i_vst_chk_982 (by omega) (by omega) else (if h : i < 125687 then checkRangeFast_sound m5i_vst_chk_983 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_984 (by omega) (by omega))) else (if h : i < 126045 then (if h : i < 125916 then checkRangeFast_sound m5i_vst_chk_985 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_986 (by omega) (by omega)) else (if h : i < 126155 then checkRangeFast_sound m5i_vst_chk_987 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_988 (by omega) (by omega))))
                else
                  (if h : i < 126752 then (if h : i < 126464 then (if h : i < 126337 then checkRangeFast_sound m5i_vst_chk_989 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_990 (by omega) (by omega)) else (if h : i < 126591 then checkRangeFast_sound m5i_vst_chk_991 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_992 (by omega) (by omega))) else (if h : i < 126967 then (if h : i < 126874 then checkRangeFast_sound m5i_vst_chk_993 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_994 (by omega) (by omega)) else (if h : i < 127098 then checkRangeFast_sound m5i_vst_chk_995 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_996 (by omega) (by omega))))
              else
                if h : i < 128126 then
                  (if h : i < 127638 then (if h : i < 127366 then checkRangeFast_sound m5i_vst_chk_997 (by omega) (by omega) else (if h : i < 127507 then checkRangeFast_sound m5i_vst_chk_998 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_999 (by omega) (by omega))) else (if h : i < 127888 then (if h : i < 127766 then checkRangeFast_sound m5i_vst_chk_1000 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1001 (by omega) (by omega)) else (if h : i < 128007 then checkRangeFast_sound m5i_vst_chk_1002 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1003 (by omega) (by omega))))
                else
                  (if h : i < 128664 then (if h : i < 128401 then (if h : i < 128269 then checkRangeFast_sound m5i_vst_chk_1004 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1005 (by omega) (by omega)) else (if h : i < 128533 then checkRangeFast_sound m5i_vst_chk_1006 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1007 (by omega) (by omega))) else (if h : i < 128930 then (if h : i < 128802 then checkRangeFast_sound m5i_vst_chk_1008 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1009 (by omega) (by omega)) else (if h : i < 129082 then checkRangeFast_sound m5i_vst_chk_1010 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1011 (by omega) (by omega))))
          else
            if h : i < 133447 then
              if h : i < 131314 then
                if h : i < 130219 then
                  (if h : i < 129643 then (if h : i < 129353 then checkRangeFast_sound m5i_vst_chk_1012 (by omega) (by omega) else (if h : i < 129497 then checkRangeFast_sound m5i_vst_chk_1013 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1014 (by omega) (by omega))) else (if h : i < 129953 then (if h : i < 129799 then checkRangeFast_sound m5i_vst_chk_1015 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1016 (by omega) (by omega)) else (if h : i < 130100 then checkRangeFast_sound m5i_vst_chk_1017 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1018 (by omega) (by omega))))
                else
                  (if h : i < 130778 then (if h : i < 130497 then (if h : i < 130356 then checkRangeFast_sound m5i_vst_chk_1019 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1020 (by omega) (by omega)) else (if h : i < 130645 then checkRangeFast_sound m5i_vst_chk_1021 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1022 (by omega) (by omega))) else (if h : i < 131037 then (if h : i < 130910 then checkRangeFast_sound m5i_vst_chk_1023 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1024 (by omega) (by omega)) else (if h : i < 131189 then checkRangeFast_sound m5i_vst_chk_1025 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1026 (by omega) (by omega))))
              else
                if h : i < 132302 then
                  (if h : i < 131745 then (if h : i < 131460 then checkRangeFast_sound m5i_vst_chk_1027 (by omega) (by omega) else (if h : i < 131595 then checkRangeFast_sound m5i_vst_chk_1028 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1029 (by omega) (by omega))) else (if h : i < 132025 then (if h : i < 131888 then checkRangeFast_sound m5i_vst_chk_1030 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1031 (by omega) (by omega)) else (if h : i < 132172 then checkRangeFast_sound m5i_vst_chk_1032 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1033 (by omega) (by omega))))
                else
                  (if h : i < 132909 then (if h : i < 132597 then (if h : i < 132442 then checkRangeFast_sound m5i_vst_chk_1034 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1035 (by omega) (by omega)) else (if h : i < 132735 then checkRangeFast_sound m5i_vst_chk_1036 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1037 (by omega) (by omega))) else (if h : i < 133152 then (if h : i < 133030 then checkRangeFast_sound m5i_vst_chk_1038 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1039 (by omega) (by omega)) else (if h : i < 133295 then checkRangeFast_sound m5i_vst_chk_1040 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1041 (by omega) (by omega))))
            else
              if h : i < 135556 then
                if h : i < 134471 then
                  (if h : i < 133873 then (if h : i < 133591 then checkRangeFast_sound m5i_vst_chk_1042 (by omega) (by omega) else (if h : i < 133722 then checkRangeFast_sound m5i_vst_chk_1043 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1044 (by omega) (by omega))) else (if h : i < 134166 then (if h : i < 134025 then checkRangeFast_sound m5i_vst_chk_1045 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1046 (by omega) (by omega)) else (if h : i < 134310 then checkRangeFast_sound m5i_vst_chk_1047 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1048 (by omega) (by omega))))
                else
                  (if h : i < 134998 then (if h : i < 134717 then (if h : i < 134586 then checkRangeFast_sound m5i_vst_chk_1049 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1050 (by omega) (by omega)) else (if h : i < 134848 then checkRangeFast_sound m5i_vst_chk_1051 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1052 (by omega) (by omega))) else (if h : i < 135263 then (if h : i < 135146 then checkRangeFast_sound m5i_vst_chk_1053 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1054 (by omega) (by omega)) else (if h : i < 135399 then checkRangeFast_sound m5i_vst_chk_1055 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1056 (by omega) (by omega))))
              else
                if h : i < 136485 then
                  (if h : i < 135989 then (if h : i < 135679 then checkRangeFast_sound m5i_vst_chk_1057 (by omega) (by omega) else (if h : i < 135846 then checkRangeFast_sound m5i_vst_chk_1058 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1059 (by omega) (by omega))) else (if h : i < 136205 then (if h : i < 136098 then checkRangeFast_sound m5i_vst_chk_1060 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1061 (by omega) (by omega)) else (if h : i < 136346 then checkRangeFast_sound m5i_vst_chk_1062 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1063 (by omega) (by omega))))
                else
                  (if h : i < 137035 then (if h : i < 136748 then (if h : i < 136596 then checkRangeFast_sound m5i_vst_chk_1064 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1065 (by omega) (by omega)) else (if h : i < 136868 then checkRangeFast_sound m5i_vst_chk_1066 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1067 (by omega) (by omega))) else (if h : i < 137289 then (if h : i < 137159 then checkRangeFast_sound m5i_vst_chk_1068 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1069 (by omega) (by omega)) else (if h : i < 137441 then checkRangeFast_sound m5i_vst_chk_1070 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1071 (by omega) (by omega))))
        else
          if h : i < 146124 then
            if h : i < 141644 then
              if h : i < 139501 then
                if h : i < 138543 then
                  (if h : i < 137978 then (if h : i < 137699 then checkRangeFast_sound m5i_vst_chk_1072 (by omega) (by omega) else (if h : i < 137843 then checkRangeFast_sound m5i_vst_chk_1073 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1074 (by omega) (by omega))) else (if h : i < 138269 then (if h : i < 138114 then checkRangeFast_sound m5i_vst_chk_1075 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1076 (by omega) (by omega)) else (if h : i < 138405 then checkRangeFast_sound m5i_vst_chk_1077 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1078 (by omega) (by omega))))
                else
                  (if h : i < 138930 then (if h : i < 138678 then checkRangeFast_sound m5i_vst_chk_1079 (by omega) (by omega) else (if h : i < 138787 then checkRangeFast_sound m5i_vst_chk_1080 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1081 (by omega) (by omega))) else (if h : i < 139213 then (if h : i < 139073 then checkRangeFast_sound m5i_vst_chk_1082 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1083 (by omega) (by omega)) else (if h : i < 139372 then checkRangeFast_sound m5i_vst_chk_1084 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1085 (by omega) (by omega))))
              else
                if h : i < 140501 then
                  (if h : i < 139932 then (if h : i < 139651 then checkRangeFast_sound m5i_vst_chk_1086 (by omega) (by omega) else (if h : i < 139789 then checkRangeFast_sound m5i_vst_chk_1087 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1088 (by omega) (by omega))) else (if h : i < 140218 then (if h : i < 140069 then checkRangeFast_sound m5i_vst_chk_1089 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1090 (by omega) (by omega)) else (if h : i < 140356 then checkRangeFast_sound m5i_vst_chk_1091 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1092 (by omega) (by omega))))
                else
                  (if h : i < 141021 then (if h : i < 140764 then (if h : i < 140638 then checkRangeFast_sound m5i_vst_chk_1093 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1094 (by omega) (by omega)) else (if h : i < 140894 then checkRangeFast_sound m5i_vst_chk_1095 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1096 (by omega) (by omega))) else (if h : i < 141288 then (if h : i < 141155 then checkRangeFast_sound m5i_vst_chk_1097 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1098 (by omega) (by omega)) else (if h : i < 141456 then checkRangeFast_sound m5i_vst_chk_1099 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1100 (by omega) (by omega))))
            else
              if h : i < 144243 then
                if h : i < 142677 then
                  (if h : i < 142075 then (if h : i < 141789 then checkRangeFast_sound m5i_vst_chk_1101 (by omega) (by omega) else (if h : i < 141934 then checkRangeFast_sound m5i_vst_chk_1102 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1103 (by omega) (by omega))) else (if h : i < 142370 then (if h : i < 142227 then checkRangeFast_sound m5i_vst_chk_1104 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1105 (by omega) (by omega)) else (if h : i < 142498 then checkRangeFast_sound m5i_vst_chk_1106 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1107 (by omega) (by omega))))
                else
                  (if h : i < 143294 then (if h : i < 142965 then (if h : i < 142790 then checkRangeFast_sound m5i_vst_chk_1108 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1109 (by omega) (by omega)) else (if h : i < 143123 then checkRangeFast_sound m5i_vst_chk_1110 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1111 (by omega) (by omega))) else (if h : i < 143632 then (if h : i < 143457 then checkRangeFast_sound m5i_vst_chk_1112 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1113 (by omega) (by omega)) else (if h : i < 144123 then checkRangeFast_sound m5i_vst_chk_1114 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1115 (by omega) (by omega))))
              else
                if h : i < 145057 then
                  (if h : i < 144590 then (if h : i < 144367 then checkRangeFast_sound m5i_vst_chk_1116 (by omega) (by omega) else (if h : i < 144479 then checkRangeFast_sound m5i_vst_chk_1117 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1118 (by omega) (by omega))) else (if h : i < 144820 then (if h : i < 144701 then checkRangeFast_sound m5i_vst_chk_1119 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1120 (by omega) (by omega)) else (if h : i < 144937 then checkRangeFast_sound m5i_vst_chk_1121 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1122 (by omega) (by omega))))
                else
                  (if h : i < 145605 then (if h : i < 145322 then (if h : i < 145194 then checkRangeFast_sound m5i_vst_chk_1123 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1124 (by omega) (by omega)) else (if h : i < 145461 then checkRangeFast_sound m5i_vst_chk_1125 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1126 (by omega) (by omega))) else (if h : i < 145850 then (if h : i < 145723 then checkRangeFast_sound m5i_vst_chk_1127 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1128 (by omega) (by omega)) else (if h : i < 146000 then checkRangeFast_sound m5i_vst_chk_1129 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1130 (by omega) (by omega))))
          else
            if h : i < 150455 then
              if h : i < 148367 then
                if h : i < 147091 then
                  (if h : i < 146552 then (if h : i < 146274 then checkRangeFast_sound m5i_vst_chk_1131 (by omega) (by omega) else (if h : i < 146415 then checkRangeFast_sound m5i_vst_chk_1132 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1133 (by omega) (by omega))) else (if h : i < 146805 then (if h : i < 146665 then checkRangeFast_sound m5i_vst_chk_1134 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1135 (by omega) (by omega)) else (if h : i < 146952 then checkRangeFast_sound m5i_vst_chk_1136 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1137 (by omega) (by omega))))
                else
                  (if h : i < 147731 then (if h : i < 147386 then (if h : i < 147238 then checkRangeFast_sound m5i_vst_chk_1138 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1139 (by omega) (by omega)) else (if h : i < 147555 then checkRangeFast_sound m5i_vst_chk_1140 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1141 (by omega) (by omega))) else (if h : i < 148066 then (if h : i < 147879 then checkRangeFast_sound m5i_vst_chk_1142 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1143 (by omega) (by omega)) else (if h : i < 148198 then checkRangeFast_sound m5i_vst_chk_1144 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1145 (by omega) (by omega))))
              else
                if h : i < 149306 then
                  (if h : i < 148842 then (if h : i < 148545 then checkRangeFast_sound m5i_vst_chk_1146 (by omega) (by omega) else (if h : i < 148724 then checkRangeFast_sound m5i_vst_chk_1147 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1148 (by omega) (by omega))) else (if h : i < 149074 then (if h : i < 148971 then checkRangeFast_sound m5i_vst_chk_1149 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1150 (by omega) (by omega)) else (if h : i < 149188 then checkRangeFast_sound m5i_vst_chk_1151 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1152 (by omega) (by omega))))
                else
                  (if h : i < 149923 then (if h : i < 149595 then (if h : i < 149442 then checkRangeFast_sound m5i_vst_chk_1153 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1154 (by omega) (by omega)) else (if h : i < 149753 then checkRangeFast_sound m5i_vst_chk_1155 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1156 (by omega) (by omega))) else (if h : i < 150184 then (if h : i < 150061 then checkRangeFast_sound m5i_vst_chk_1157 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1158 (by omega) (by omega)) else (if h : i < 150314 then checkRangeFast_sound m5i_vst_chk_1159 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1160 (by omega) (by omega))))
            else
              if h : i < 152441 then
                if h : i < 151348 then
                  (if h : i < 150843 then (if h : i < 150588 then checkRangeFast_sound m5i_vst_chk_1161 (by omega) (by omega) else (if h : i < 150708 then checkRangeFast_sound m5i_vst_chk_1162 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1163 (by omega) (by omega))) else (if h : i < 151096 then (if h : i < 150975 then checkRangeFast_sound m5i_vst_chk_1164 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1165 (by omega) (by omega)) else (if h : i < 151228 then checkRangeFast_sound m5i_vst_chk_1166 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1167 (by omega) (by omega))))
                else
                  (if h : i < 151855 then (if h : i < 151602 then (if h : i < 151474 then checkRangeFast_sound m5i_vst_chk_1168 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1169 (by omega) (by omega)) else (if h : i < 151725 then checkRangeFast_sound m5i_vst_chk_1170 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1171 (by omega) (by omega))) else (if h : i < 152149 then (if h : i < 152006 then checkRangeFast_sound m5i_vst_chk_1172 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1173 (by omega) (by omega)) else (if h : i < 152295 then checkRangeFast_sound m5i_vst_chk_1174 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1175 (by omega) (by omega))))
              else
                if h : i < 153395 then
                  (if h : i < 152809 then (if h : i < 152545 then checkRangeFast_sound m5i_vst_chk_1176 (by omega) (by omega) else (if h : i < 152684 then checkRangeFast_sound m5i_vst_chk_1177 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1178 (by omega) (by omega))) else (if h : i < 153092 then (if h : i < 152952 then checkRangeFast_sound m5i_vst_chk_1179 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1180 (by omega) (by omega)) else (if h : i < 153246 then checkRangeFast_sound m5i_vst_chk_1181 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1182 (by omega) (by omega))))
                else
                  (if h : i < 153964 then (if h : i < 153682 then (if h : i < 153542 then checkRangeFast_sound m5i_vst_chk_1183 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1184 (by omega) (by omega)) else (if h : i < 153816 then checkRangeFast_sound m5i_vst_chk_1185 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1186 (by omega) (by omega))) else (if h : i < 154242 then (if h : i < 154116 then checkRangeFast_sound m5i_vst_chk_1187 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1188 (by omega) (by omega)) else (if h : i < 154395 then checkRangeFast_sound m5i_vst_chk_1189 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1190 (by omega) (by omega))))
      else
        if h : i < 171437 then
          if h : i < 163296 then
            if h : i < 158922 then
              if h : i < 156617 then
                if h : i < 155601 then
                  (if h : i < 154996 then (if h : i < 154700 then checkRangeFast_sound m5i_vst_chk_1191 (by omega) (by omega) else (if h : i < 154853 then checkRangeFast_sound m5i_vst_chk_1192 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1193 (by omega) (by omega))) else (if h : i < 155314 then (if h : i < 155156 then checkRangeFast_sound m5i_vst_chk_1194 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1195 (by omega) (by omega)) else (if h : i < 155465 then checkRangeFast_sound m5i_vst_chk_1196 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1197 (by omega) (by omega))))
                else
                  (if h : i < 156039 then (if h : i < 155756 then checkRangeFast_sound m5i_vst_chk_1198 (by omega) (by omega) else (if h : i < 155896 then checkRangeFast_sound m5i_vst_chk_1199 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1200 (by omega) (by omega))) else (if h : i < 156312 then (if h : i < 156173 then checkRangeFast_sound m5i_vst_chk_1201 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1202 (by omega) (by omega)) else (if h : i < 156479 then checkRangeFast_sound m5i_vst_chk_1203 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1204 (by omega) (by omega))))
              else
                if h : i < 157673 then
                  (if h : i < 157017 then (if h : i < 156741 then checkRangeFast_sound m5i_vst_chk_1205 (by omega) (by omega) else (if h : i < 156876 then checkRangeFast_sound m5i_vst_chk_1206 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1207 (by omega) (by omega))) else (if h : i < 157331 then (if h : i < 157165 then checkRangeFast_sound m5i_vst_chk_1208 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1209 (by omega) (by omega)) else (if h : i < 157503 then checkRangeFast_sound m5i_vst_chk_1210 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1211 (by omega) (by omega))))
                else
                  (if h : i < 158295 then (if h : i < 157967 then (if h : i < 157822 then checkRangeFast_sound m5i_vst_chk_1212 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1213 (by omega) (by omega)) else (if h : i < 158107 then checkRangeFast_sound m5i_vst_chk_1214 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1215 (by omega) (by omega))) else (if h : i < 158581 then (if h : i < 158451 then checkRangeFast_sound m5i_vst_chk_1216 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1217 (by omega) (by omega)) else (if h : i < 158747 then checkRangeFast_sound m5i_vst_chk_1218 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1219 (by omega) (by omega))))
            else
              if h : i < 161365 then
                if h : i < 160104 then
                  (if h : i < 159506 then (if h : i < 159129 then checkRangeFast_sound m5i_vst_chk_1220 (by omega) (by omega) else (if h : i < 159339 then checkRangeFast_sound m5i_vst_chk_1221 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1222 (by omega) (by omega))) else (if h : i < 159834 then (if h : i < 159673 then checkRangeFast_sound m5i_vst_chk_1223 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1224 (by omega) (by omega)) else (if h : i < 159970 then checkRangeFast_sound m5i_vst_chk_1225 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1226 (by omega) (by omega))))
                else
                  (if h : i < 160716 then (if h : i < 160393 then (if h : i < 160250 then checkRangeFast_sound m5i_vst_chk_1227 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1228 (by omega) (by omega)) else (if h : i < 160547 then checkRangeFast_sound m5i_vst_chk_1229 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1230 (by omega) (by omega))) else (if h : i < 161042 then (if h : i < 160864 then checkRangeFast_sound m5i_vst_chk_1231 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1232 (by omega) (by omega)) else (if h : i < 161175 then checkRangeFast_sound m5i_vst_chk_1233 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1234 (by omega) (by omega))))
              else
                if h : i < 162365 then
                  (if h : i < 161934 then (if h : i < 161523 then checkRangeFast_sound m5i_vst_chk_1235 (by omega) (by omega) else (if h : i < 161820 then checkRangeFast_sound m5i_vst_chk_1236 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1237 (by omega) (by omega))) else (if h : i < 162155 then (if h : i < 162076 then checkRangeFast_sound m5i_vst_chk_1238 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1239 (by omega) (by omega)) else (if h : i < 162254 then checkRangeFast_sound m5i_vst_chk_1240 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1241 (by omega) (by omega))))
                else
                  (if h : i < 162812 then (if h : i < 162586 then (if h : i < 162479 then checkRangeFast_sound m5i_vst_chk_1242 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1243 (by omega) (by omega)) else (if h : i < 162698 then checkRangeFast_sound m5i_vst_chk_1244 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1245 (by omega) (by omega))) else (if h : i < 163042 then (if h : i < 162921 then checkRangeFast_sound m5i_vst_chk_1246 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1247 (by omega) (by omega)) else (if h : i < 163164 then checkRangeFast_sound m5i_vst_chk_1248 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1249 (by omega) (by omega))))
          else
            if h : i < 167195 then
              if h : i < 165201 then
                if h : i < 164179 then
                  (if h : i < 163652 then (if h : i < 163422 then checkRangeFast_sound m5i_vst_chk_1250 (by omega) (by omega) else (if h : i < 163531 then checkRangeFast_sound m5i_vst_chk_1251 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1252 (by omega) (by omega))) else (if h : i < 163895 then (if h : i < 163777 then checkRangeFast_sound m5i_vst_chk_1253 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1254 (by omega) (by omega)) else (if h : i < 164045 then checkRangeFast_sound m5i_vst_chk_1255 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1256 (by omega) (by omega))))
                else
                  (if h : i < 164766 then (if h : i < 164417 then (if h : i < 164294 then checkRangeFast_sound m5i_vst_chk_1257 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1258 (by omega) (by omega)) else (if h : i < 164567 then checkRangeFast_sound m5i_vst_chk_1259 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1260 (by omega) (by omega))) else (if h : i < 165001 then (if h : i < 164878 then checkRangeFast_sound m5i_vst_chk_1261 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1262 (by omega) (by omega)) else (if h : i < 165103 then checkRangeFast_sound m5i_vst_chk_1263 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1264 (by omega) (by omega))))
              else
                if h : i < 165990 then
                  (if h : i < 165533 then (if h : i < 165318 then checkRangeFast_sound m5i_vst_chk_1265 (by omega) (by omega) else (if h : i < 165420 then checkRangeFast_sound m5i_vst_chk_1266 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1267 (by omega) (by omega))) else (if h : i < 165761 then (if h : i < 165636 then checkRangeFast_sound m5i_vst_chk_1268 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1269 (by omega) (by omega)) else (if h : i < 165867 then checkRangeFast_sound m5i_vst_chk_1270 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1271 (by omega) (by omega))))
                else
                  (if h : i < 166462 then (if h : i < 166195 then (if h : i < 166099 then checkRangeFast_sound m5i_vst_chk_1272 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1273 (by omega) (by omega)) else (if h : i < 166346 then checkRangeFast_sound m5i_vst_chk_1274 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1275 (by omega) (by omega))) else (if h : i < 166749 then (if h : i < 166598 then checkRangeFast_sound m5i_vst_chk_1276 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1277 (by omega) (by omega)) else (if h : i < 166871 then checkRangeFast_sound m5i_vst_chk_1278 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1279 (by omega) (by omega))))
            else
              if h : i < 169145 then
                if h : i < 168067 then
                  (if h : i < 167581 then (if h : i < 167355 then checkRangeFast_sound m5i_vst_chk_1280 (by omega) (by omega) else (if h : i < 167471 then checkRangeFast_sound m5i_vst_chk_1281 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1282 (by omega) (by omega))) else (if h : i < 167819 then (if h : i < 167699 then checkRangeFast_sound m5i_vst_chk_1283 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1284 (by omega) (by omega)) else (if h : i < 167928 then checkRangeFast_sound m5i_vst_chk_1285 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1286 (by omega) (by omega))))
                else
                  (if h : i < 168569 then (if h : i < 168316 then (if h : i < 168189 then checkRangeFast_sound m5i_vst_chk_1287 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1288 (by omega) (by omega)) else (if h : i < 168449 then checkRangeFast_sound m5i_vst_chk_1289 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1290 (by omega) (by omega))) else (if h : i < 168864 then (if h : i < 168724 then checkRangeFast_sound m5i_vst_chk_1291 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1292 (by omega) (by omega)) else (if h : i < 169010 then checkRangeFast_sound m5i_vst_chk_1293 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1294 (by omega) (by omega))))
              else
                if h : i < 170154 then
                  (if h : i < 169595 then (if h : i < 169278 then checkRangeFast_sound m5i_vst_chk_1295 (by omega) (by omega) else (if h : i < 169436 then checkRangeFast_sound m5i_vst_chk_1296 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1297 (by omega) (by omega))) else (if h : i < 169863 then (if h : i < 169735 then checkRangeFast_sound m5i_vst_chk_1298 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1299 (by omega) (by omega)) else (if h : i < 170004 then checkRangeFast_sound m5i_vst_chk_1300 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1301 (by omega) (by omega))))
                else
                  (if h : i < 170808 then (if h : i < 170461 then (if h : i < 170302 then checkRangeFast_sound m5i_vst_chk_1302 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1303 (by omega) (by omega)) else (if h : i < 170623 then checkRangeFast_sound m5i_vst_chk_1304 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1305 (by omega) (by omega))) else (if h : i < 171151 then (if h : i < 171007 then checkRangeFast_sound m5i_vst_chk_1306 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1307 (by omega) (by omega)) else (if h : i < 171304 then checkRangeFast_sound m5i_vst_chk_1308 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1309 (by omega) (by omega))))
        else
          if h : i < 179083 then
            if h : i < 175377 then
              if h : i < 173526 then
                if h : i < 172396 then
                  (if h : i < 171843 then (if h : i < 171574 then checkRangeFast_sound m5i_vst_chk_1310 (by omega) (by omega) else (if h : i < 171703 then checkRangeFast_sound m5i_vst_chk_1311 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1312 (by omega) (by omega))) else (if h : i < 172122 then (if h : i < 171964 then checkRangeFast_sound m5i_vst_chk_1313 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1314 (by omega) (by omega)) else (if h : i < 172253 then checkRangeFast_sound m5i_vst_chk_1315 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1316 (by omega) (by omega))))
                else
                  (if h : i < 173022 then (if h : i < 172749 then (if h : i < 172543 then checkRangeFast_sound m5i_vst_chk_1317 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1318 (by omega) (by omega)) else (if h : i < 172876 then checkRangeFast_sound m5i_vst_chk_1319 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1320 (by omega) (by omega))) else (if h : i < 173279 then (if h : i < 173147 then checkRangeFast_sound m5i_vst_chk_1321 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1322 (by omega) (by omega)) else (if h : i < 173420 then checkRangeFast_sound m5i_vst_chk_1323 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1324 (by omega) (by omega))))
              else
                if h : i < 174324 then
                  (if h : i < 173914 then (if h : i < 173647 then checkRangeFast_sound m5i_vst_chk_1325 (by omega) (by omega) else (if h : i < 173805 then checkRangeFast_sound m5i_vst_chk_1326 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1327 (by omega) (by omega))) else (if h : i < 174110 then (if h : i < 174023 then checkRangeFast_sound m5i_vst_chk_1328 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1329 (by omega) (by omega)) else (if h : i < 174222 then checkRangeFast_sound m5i_vst_chk_1330 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1331 (by omega) (by omega))))
                else
                  (if h : i < 174829 then (if h : i < 174583 then (if h : i < 174460 then checkRangeFast_sound m5i_vst_chk_1332 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1333 (by omega) (by omega)) else (if h : i < 174712 then checkRangeFast_sound m5i_vst_chk_1334 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1335 (by omega) (by omega))) else (if h : i < 175115 then (if h : i < 174971 then checkRangeFast_sound m5i_vst_chk_1336 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1337 (by omega) (by omega)) else (if h : i < 175247 then checkRangeFast_sound m5i_vst_chk_1338 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1339 (by omega) (by omega))))
            else
              if h : i < 177359 then
                if h : i < 176511 then
                  (if h : i < 175820 then (if h : i < 175500 then checkRangeFast_sound m5i_vst_chk_1340 (by omega) (by omega) else (if h : i < 175659 then checkRangeFast_sound m5i_vst_chk_1341 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1342 (by omega) (by omega))) else (if h : i < 176107 then (if h : i < 175961 then checkRangeFast_sound m5i_vst_chk_1343 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1344 (by omega) (by omega)) else (if h : i < 176261 then checkRangeFast_sound m5i_vst_chk_1345 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1346 (by omega) (by omega))))
                else
                  (if h : i < 176958 then (if h : i < 176759 then (if h : i < 176629 then checkRangeFast_sound m5i_vst_chk_1347 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1348 (by omega) (by omega)) else (if h : i < 176856 then checkRangeFast_sound m5i_vst_chk_1349 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1350 (by omega) (by omega))) else (if h : i < 177169 then (if h : i < 177063 then checkRangeFast_sound m5i_vst_chk_1351 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1352 (by omega) (by omega)) else (if h : i < 177267 then checkRangeFast_sound m5i_vst_chk_1353 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1354 (by omega) (by omega))))
              else
                if h : i < 178125 then
                  (if h : i < 177677 then (if h : i < 177468 then checkRangeFast_sound m5i_vst_chk_1355 (by omega) (by omega) else (if h : i < 177566 then checkRangeFast_sound m5i_vst_chk_1356 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1357 (by omega) (by omega))) else (if h : i < 177889 then (if h : i < 177776 then checkRangeFast_sound m5i_vst_chk_1358 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1359 (by omega) (by omega)) else (if h : i < 178016 then checkRangeFast_sound m5i_vst_chk_1360 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1361 (by omega) (by omega))))
                else
                  (if h : i < 178587 then (if h : i < 178376 then (if h : i < 178248 then checkRangeFast_sound m5i_vst_chk_1362 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1363 (by omega) (by omega)) else (if h : i < 178480 then checkRangeFast_sound m5i_vst_chk_1364 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1365 (by omega) (by omega))) else (if h : i < 178870 then (if h : i < 178729 then checkRangeFast_sound m5i_vst_chk_1366 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1367 (by omega) (by omega)) else (if h : i < 178978 then checkRangeFast_sound m5i_vst_chk_1368 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1369 (by omega) (by omega))))
          else
            if h : i < 183261 then
              if h : i < 181307 then
                if h : i < 180087 then
                  (if h : i < 179432 then (if h : i < 179195 then checkRangeFast_sound m5i_vst_chk_1370 (by omega) (by omega) else (if h : i < 179320 then checkRangeFast_sound m5i_vst_chk_1371 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1372 (by omega) (by omega))) else (if h : i < 179722 then (if h : i < 179596 then checkRangeFast_sound m5i_vst_chk_1373 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1374 (by omega) (by omega)) else (if h : i < 179901 then checkRangeFast_sound m5i_vst_chk_1375 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1376 (by omega) (by omega))))
                else
                  (if h : i < 180589 then (if h : i < 180335 then (if h : i < 180211 then checkRangeFast_sound m5i_vst_chk_1377 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1378 (by omega) (by omega)) else (if h : i < 180467 then checkRangeFast_sound m5i_vst_chk_1379 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1380 (by omega) (by omega))) else (if h : i < 180855 then (if h : i < 180715 then checkRangeFast_sound m5i_vst_chk_1381 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1382 (by omega) (by omega)) else (if h : i < 181018 then checkRangeFast_sound m5i_vst_chk_1383 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1384 (by omega) (by omega))))
              else
                if h : i < 182235 then
                  (if h : i < 181727 then (if h : i < 181456 then checkRangeFast_sound m5i_vst_chk_1385 (by omega) (by omega) else (if h : i < 181587 then checkRangeFast_sound m5i_vst_chk_1386 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1387 (by omega) (by omega))) else (if h : i < 181989 then (if h : i < 181864 then checkRangeFast_sound m5i_vst_chk_1388 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1389 (by omega) (by omega)) else (if h : i < 182126 then checkRangeFast_sound m5i_vst_chk_1390 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1391 (by omega) (by omega))))
                else
                  (if h : i < 182736 then (if h : i < 182482 then (if h : i < 182364 then checkRangeFast_sound m5i_vst_chk_1392 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1393 (by omega) (by omega)) else (if h : i < 182611 then checkRangeFast_sound m5i_vst_chk_1394 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1395 (by omega) (by omega))) else (if h : i < 182997 then (if h : i < 182877 then checkRangeFast_sound m5i_vst_chk_1396 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1397 (by omega) (by omega)) else (if h : i < 183127 then checkRangeFast_sound m5i_vst_chk_1398 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1399 (by omega) (by omega))))
            else
              if h : i < 185428 then
                if h : i < 184188 then
                  (if h : i < 183648 then (if h : i < 183406 then checkRangeFast_sound m5i_vst_chk_1400 (by omega) (by omega) else (if h : i < 183521 then checkRangeFast_sound m5i_vst_chk_1401 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1402 (by omega) (by omega))) else (if h : i < 183934 then (if h : i < 183796 then checkRangeFast_sound m5i_vst_chk_1403 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1404 (by omega) (by omega)) else (if h : i < 184049 then checkRangeFast_sound m5i_vst_chk_1405 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1406 (by omega) (by omega))))
                else
                  (if h : i < 184805 then (if h : i < 184477 then (if h : i < 184321 then checkRangeFast_sound m5i_vst_chk_1407 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1408 (by omega) (by omega)) else (if h : i < 184638 then checkRangeFast_sound m5i_vst_chk_1409 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1410 (by omega) (by omega))) else (if h : i < 185112 then (if h : i < 184965 then checkRangeFast_sound m5i_vst_chk_1411 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1412 (by omega) (by omega)) else (if h : i < 185269 then checkRangeFast_sound m5i_vst_chk_1413 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1414 (by omega) (by omega))))
              else
                if h : i < 186476 then
                  (if h : i < 185852 then (if h : i < 185553 then checkRangeFast_sound m5i_vst_chk_1415 (by omega) (by omega) else (if h : i < 185715 then checkRangeFast_sound m5i_vst_chk_1416 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1417 (by omega) (by omega))) else (if h : i < 186173 then (if h : i < 186009 then checkRangeFast_sound m5i_vst_chk_1418 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1419 (by omega) (by omega)) else (if h : i < 186314 then checkRangeFast_sound m5i_vst_chk_1420 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1421 (by omega) (by omega))))
                else
                  (if h : i < 187208 then (if h : i < 186968 then (if h : i < 186612 then checkRangeFast_sound m5i_vst_chk_1422 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1423 (by omega) (by omega)) else (if h : i < 187087 then checkRangeFast_sound m5i_vst_chk_1424 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1425 (by omega) (by omega))) else (if h : i < 187446 then (if h : i < 187341 then checkRangeFast_sound m5i_vst_chk_1426 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1427 (by omega) (by omega)) else (if h : i < 187585 then checkRangeFast_sound m5i_vst_chk_1428 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1429 (by omega) (by omega))))
    else
      if h : i < 224421 then
        if h : i < 205420 then
          if h : i < 196708 then
            if h : i < 191750 then
              if h : i < 189463 then
                if h : i < 188541 then
                  (if h : i < 188068 then (if h : i < 187844 then checkRangeFast_sound m5i_vst_chk_1430 (by omega) (by omega) else (if h : i < 187949 then checkRangeFast_sound m5i_vst_chk_1431 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1432 (by omega) (by omega))) else (if h : i < 188292 then (if h : i < 188178 then checkRangeFast_sound m5i_vst_chk_1433 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1434 (by omega) (by omega)) else (if h : i < 188419 then checkRangeFast_sound m5i_vst_chk_1435 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1436 (by omega) (by omega))))
                else
                  (if h : i < 188933 then (if h : i < 188663 then checkRangeFast_sound m5i_vst_chk_1437 (by omega) (by omega) else (if h : i < 188791 then checkRangeFast_sound m5i_vst_chk_1438 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1439 (by omega) (by omega))) else (if h : i < 189187 then (if h : i < 189059 then checkRangeFast_sound m5i_vst_chk_1440 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1441 (by omega) (by omega)) else (if h : i < 189321 then checkRangeFast_sound m5i_vst_chk_1442 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1443 (by omega) (by omega))))
              else
                if h : i < 190422 then
                  (if h : i < 189876 then (if h : i < 189599 then checkRangeFast_sound m5i_vst_chk_1444 (by omega) (by omega) else (if h : i < 189738 then checkRangeFast_sound m5i_vst_chk_1445 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1446 (by omega) (by omega))) else (if h : i < 190159 then (if h : i < 190015 then checkRangeFast_sound m5i_vst_chk_1447 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1448 (by omega) (by omega)) else (if h : i < 190285 then checkRangeFast_sound m5i_vst_chk_1449 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1450 (by omega) (by omega))))
                else
                  (if h : i < 190993 then (if h : i < 190674 then (if h : i < 190553 then checkRangeFast_sound m5i_vst_chk_1451 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1452 (by omega) (by omega)) else (if h : i < 190828 then checkRangeFast_sound m5i_vst_chk_1453 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1454 (by omega) (by omega))) else (if h : i < 191323 then (if h : i < 191181 then checkRangeFast_sound m5i_vst_chk_1455 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1456 (by omega) (by omega)) else (if h : i < 191548 then checkRangeFast_sound m5i_vst_chk_1457 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1458 (by omega) (by omega))))
            else
              if h : i < 193915 then
                if h : i < 192772 then
                  (if h : i < 192196 then (if h : i < 191908 then checkRangeFast_sound m5i_vst_chk_1459 (by omega) (by omega) else (if h : i < 192052 then checkRangeFast_sound m5i_vst_chk_1460 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1461 (by omega) (by omega))) else (if h : i < 192475 then (if h : i < 192340 then checkRangeFast_sound m5i_vst_chk_1462 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1463 (by omega) (by omega)) else (if h : i < 192619 then checkRangeFast_sound m5i_vst_chk_1464 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1465 (by omega) (by omega))))
                else
                  (if h : i < 193327 then (if h : i < 193043 then (if h : i < 192891 then checkRangeFast_sound m5i_vst_chk_1466 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1467 (by omega) (by omega)) else (if h : i < 193162 then checkRangeFast_sound m5i_vst_chk_1468 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1469 (by omega) (by omega))) else (if h : i < 193583 then (if h : i < 193456 then checkRangeFast_sound m5i_vst_chk_1470 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1471 (by omega) (by omega)) else (if h : i < 193779 then checkRangeFast_sound m5i_vst_chk_1472 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1473 (by omega) (by omega))))
              else
                if h : i < 195333 then
                  (if h : i < 194579 then (if h : i < 194100 then checkRangeFast_sound m5i_vst_chk_1474 (by omega) (by omega) else (if h : i < 194245 then checkRangeFast_sound m5i_vst_chk_1475 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1476 (by omega) (by omega))) else (if h : i < 195039 then (if h : i < 194905 then checkRangeFast_sound m5i_vst_chk_1477 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1478 (by omega) (by omega)) else (if h : i < 195176 then checkRangeFast_sound m5i_vst_chk_1479 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1480 (by omega) (by omega))))
                else
                  (if h : i < 196003 then (if h : i < 195653 then (if h : i < 195482 then checkRangeFast_sound m5i_vst_chk_1481 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1482 (by omega) (by omega)) else (if h : i < 195813 then checkRangeFast_sound m5i_vst_chk_1483 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1484 (by omega) (by omega))) else (if h : i < 196402 then (if h : i < 196171 then checkRangeFast_sound m5i_vst_chk_1485 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1486 (by omega) (by omega)) else (if h : i < 196551 then checkRangeFast_sound m5i_vst_chk_1487 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1488 (by omega) (by omega))))
          else
            if h : i < 201178 then
              if h : i < 198889 then
                if h : i < 197688 then
                  (if h : i < 197150 then (if h : i < 196850 then checkRangeFast_sound m5i_vst_chk_1489 (by omega) (by omega) else (if h : i < 197002 then checkRangeFast_sound m5i_vst_chk_1490 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1491 (by omega) (by omega))) else (if h : i < 197417 then (if h : i < 197300 then checkRangeFast_sound m5i_vst_chk_1492 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1493 (by omega) (by omega)) else (if h : i < 197550 then checkRangeFast_sound m5i_vst_chk_1494 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1495 (by omega) (by omega))))
                else
                  (if h : i < 198257 then (if h : i < 197971 then (if h : i < 197812 then checkRangeFast_sound m5i_vst_chk_1496 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1497 (by omega) (by omega)) else (if h : i < 198117 then checkRangeFast_sound m5i_vst_chk_1498 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1499 (by omega) (by omega))) else (if h : i < 198570 then (if h : i < 198417 then checkRangeFast_sound m5i_vst_chk_1500 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1501 (by omega) (by omega)) else (if h : i < 198733 then checkRangeFast_sound m5i_vst_chk_1502 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1503 (by omega) (by omega))))
              else
                if h : i < 199879 then
                  (if h : i < 199303 then (if h : i < 199026 then checkRangeFast_sound m5i_vst_chk_1504 (by omega) (by omega) else (if h : i < 199162 then checkRangeFast_sound m5i_vst_chk_1505 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1506 (by omega) (by omega))) else (if h : i < 199608 then (if h : i < 199447 then checkRangeFast_sound m5i_vst_chk_1507 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1508 (by omega) (by omega)) else (if h : i < 199752 then checkRangeFast_sound m5i_vst_chk_1509 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1510 (by omega) (by omega))))
                else
                  (if h : i < 200454 then (if h : i < 200166 then (if h : i < 200036 then checkRangeFast_sound m5i_vst_chk_1511 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1512 (by omega) (by omega)) else (if h : i < 200302 then checkRangeFast_sound m5i_vst_chk_1513 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1514 (by omega) (by omega))) else (if h : i < 200848 then (if h : i < 200620 then checkRangeFast_sound m5i_vst_chk_1515 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1516 (by omega) (by omega)) else (if h : i < 200987 then checkRangeFast_sound m5i_vst_chk_1517 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1518 (by omega) (by omega))))
            else
              if h : i < 203246 then
                if h : i < 202150 then
                  (if h : i < 201606 then (if h : i < 201312 then checkRangeFast_sound m5i_vst_chk_1519 (by omega) (by omega) else (if h : i < 201461 then checkRangeFast_sound m5i_vst_chk_1520 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1521 (by omega) (by omega))) else (if h : i < 201872 then (if h : i < 201742 then checkRangeFast_sound m5i_vst_chk_1522 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1523 (by omega) (by omega)) else (if h : i < 202012 then checkRangeFast_sound m5i_vst_chk_1524 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1525 (by omega) (by omega))))
                else
                  (if h : i < 202656 then (if h : i < 202393 then (if h : i < 202267 then checkRangeFast_sound m5i_vst_chk_1526 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1527 (by omega) (by omega)) else (if h : i < 202523 then checkRangeFast_sound m5i_vst_chk_1528 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1529 (by omega) (by omega))) else (if h : i < 202951 then (if h : i < 202796 then checkRangeFast_sound m5i_vst_chk_1530 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1531 (by omega) (by omega)) else (if h : i < 203091 then checkRangeFast_sound m5i_vst_chk_1532 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1533 (by omega) (by omega))))
              else
                if h : i < 204232 then
                  (if h : i < 203674 then (if h : i < 203393 then checkRangeFast_sound m5i_vst_chk_1534 (by omega) (by omega) else (if h : i < 203533 then checkRangeFast_sound m5i_vst_chk_1535 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1536 (by omega) (by omega))) else (if h : i < 203940 then (if h : i < 203817 then checkRangeFast_sound m5i_vst_chk_1537 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1538 (by omega) (by omega)) else (if h : i < 204094 then checkRangeFast_sound m5i_vst_chk_1539 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1540 (by omega) (by omega))))
                else
                  (if h : i < 204820 then (if h : i < 204528 then (if h : i < 204388 then checkRangeFast_sound m5i_vst_chk_1541 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1542 (by omega) (by omega)) else (if h : i < 204667 then checkRangeFast_sound m5i_vst_chk_1543 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1544 (by omega) (by omega))) else (if h : i < 205123 then (if h : i < 204964 then checkRangeFast_sound m5i_vst_chk_1545 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1546 (by omega) (by omega)) else (if h : i < 205262 then checkRangeFast_sound m5i_vst_chk_1547 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1548 (by omega) (by omega))))
        else
          if h : i < 214661 then
            if h : i < 210010 then
              if h : i < 207682 then
                if h : i < 206651 then
                  (if h : i < 205922 then (if h : i < 205565 then checkRangeFast_sound m5i_vst_chk_1549 (by omega) (by omega) else (if h : i < 205739 then checkRangeFast_sound m5i_vst_chk_1550 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1551 (by omega) (by omega))) else (if h : i < 206324 then (if h : i < 206105 then checkRangeFast_sound m5i_vst_chk_1552 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1553 (by omega) (by omega)) else (if h : i < 206499 then checkRangeFast_sound m5i_vst_chk_1554 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1555 (by omega) (by omega))))
                else
                  (if h : i < 207071 then (if h : i < 206807 then checkRangeFast_sound m5i_vst_chk_1556 (by omega) (by omega) else (if h : i < 206927 then checkRangeFast_sound m5i_vst_chk_1557 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1558 (by omega) (by omega))) else (if h : i < 207364 then (if h : i < 207215 then checkRangeFast_sound m5i_vst_chk_1559 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1560 (by omega) (by omega)) else (if h : i < 207535 then checkRangeFast_sound m5i_vst_chk_1561 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1562 (by omega) (by omega))))
              else
                if h : i < 208969 then
                  (if h : i < 208410 then (if h : i < 207852 then checkRangeFast_sound m5i_vst_chk_1563 (by omega) (by omega) else (if h : i < 208265 then checkRangeFast_sound m5i_vst_chk_1564 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1565 (by omega) (by omega))) else (if h : i < 208699 then (if h : i < 208561 then checkRangeFast_sound m5i_vst_chk_1566 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1567 (by omega) (by omega)) else (if h : i < 208844 then checkRangeFast_sound m5i_vst_chk_1568 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1569 (by omega) (by omega))))
                else
                  (if h : i < 209495 then (if h : i < 209240 then (if h : i < 209104 then checkRangeFast_sound m5i_vst_chk_1570 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1571 (by omega) (by omega)) else (if h : i < 209369 then checkRangeFast_sound m5i_vst_chk_1572 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1573 (by omega) (by omega))) else (if h : i < 209762 then (if h : i < 209628 then checkRangeFast_sound m5i_vst_chk_1574 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1575 (by omega) (by omega)) else (if h : i < 209885 then checkRangeFast_sound m5i_vst_chk_1576 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1577 (by omega) (by omega))))
            else
              if h : i < 212164 then
                if h : i < 211008 then
                  (if h : i < 210437 then (if h : i < 210157 then checkRangeFast_sound m5i_vst_chk_1578 (by omega) (by omega) else (if h : i < 210301 then checkRangeFast_sound m5i_vst_chk_1579 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1580 (by omega) (by omega))) else (if h : i < 210711 then (if h : i < 210570 then checkRangeFast_sound m5i_vst_chk_1581 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1582 (by omega) (by omega)) else (if h : i < 210847 then checkRangeFast_sound m5i_vst_chk_1583 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1584 (by omega) (by omega))))
                else
                  (if h : i < 211576 then (if h : i < 211298 then (if h : i < 211152 then checkRangeFast_sound m5i_vst_chk_1585 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1586 (by omega) (by omega)) else (if h : i < 211435 then checkRangeFast_sound m5i_vst_chk_1587 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1588 (by omega) (by omega))) else (if h : i < 211875 then (if h : i < 211730 then checkRangeFast_sound m5i_vst_chk_1589 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1590 (by omega) (by omega)) else (if h : i < 212018 then checkRangeFast_sound m5i_vst_chk_1591 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1592 (by omega) (by omega))))
              else
                if h : i < 213210 then
                  (if h : i < 212601 then (if h : i < 212303 then checkRangeFast_sound m5i_vst_chk_1593 (by omega) (by omega) else (if h : i < 212459 then checkRangeFast_sound m5i_vst_chk_1594 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1595 (by omega) (by omega))) else (if h : i < 212889 then (if h : i < 212752 then checkRangeFast_sound m5i_vst_chk_1596 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1597 (by omega) (by omega)) else (if h : i < 213048 then checkRangeFast_sound m5i_vst_chk_1598 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1599 (by omega) (by omega))))
                else
                  (if h : i < 213946 then (if h : i < 213546 then (if h : i < 213401 then checkRangeFast_sound m5i_vst_chk_1600 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1601 (by omega) (by omega)) else (if h : i < 213774 then checkRangeFast_sound m5i_vst_chk_1602 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1603 (by omega) (by omega))) else (if h : i < 214314 then (if h : i < 214123 then checkRangeFast_sound m5i_vst_chk_1604 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1605 (by omega) (by omega)) else (if h : i < 214458 then checkRangeFast_sound m5i_vst_chk_1606 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1607 (by omega) (by omega))))
          else
            if h : i < 219488 then
              if h : i < 217502 then
                if h : i < 215841 then
                  (if h : i < 215148 then (if h : i < 214812 then checkRangeFast_sound m5i_vst_chk_1608 (by omega) (by omega) else (if h : i < 214997 then checkRangeFast_sound m5i_vst_chk_1609 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1610 (by omega) (by omega))) else (if h : i < 215488 then (if h : i < 215339 then checkRangeFast_sound m5i_vst_chk_1611 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1612 (by omega) (by omega)) else (if h : i < 215628 then checkRangeFast_sound m5i_vst_chk_1613 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1614 (by omega) (by omega))))
                else
                  (if h : i < 216475 then (if h : i < 216167 then (if h : i < 215982 then checkRangeFast_sound m5i_vst_chk_1615 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1616 (by omega) (by omega)) else (if h : i < 216315 then checkRangeFast_sound m5i_vst_chk_1617 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1618 (by omega) (by omega))) else (if h : i < 216806 then (if h : i < 216669 then checkRangeFast_sound m5i_vst_chk_1619 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1620 (by omega) (by omega)) else (if h : i < 217367 then checkRangeFast_sound m5i_vst_chk_1621 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1622 (by omega) (by omega))))
              else
                if h : i < 218400 then
                  (if h : i < 217907 then (if h : i < 217629 then checkRangeFast_sound m5i_vst_chk_1623 (by omega) (by omega) else (if h : i < 217778 then checkRangeFast_sound m5i_vst_chk_1624 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1625 (by omega) (by omega))) else (if h : i < 218149 then (if h : i < 218030 then checkRangeFast_sound m5i_vst_chk_1626 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1627 (by omega) (by omega)) else (if h : i < 218266 then checkRangeFast_sound m5i_vst_chk_1628 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1629 (by omega) (by omega))))
                else
                  (if h : i < 218945 then (if h : i < 218682 then (if h : i < 218529 then checkRangeFast_sound m5i_vst_chk_1630 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1631 (by omega) (by omega)) else (if h : i < 218814 then checkRangeFast_sound m5i_vst_chk_1632 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1633 (by omega) (by omega))) else (if h : i < 219217 then (if h : i < 219084 then checkRangeFast_sound m5i_vst_chk_1634 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1635 (by omega) (by omega)) else (if h : i < 219347 then checkRangeFast_sound m5i_vst_chk_1636 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1637 (by omega) (by omega))))
            else
              if h : i < 221829 then
                if h : i < 220488 then
                  (if h : i < 219911 then (if h : i < 219622 then checkRangeFast_sound m5i_vst_chk_1638 (by omega) (by omega) else (if h : i < 219769 then checkRangeFast_sound m5i_vst_chk_1639 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1640 (by omega) (by omega))) else (if h : i < 220188 then (if h : i < 220050 then checkRangeFast_sound m5i_vst_chk_1641 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1642 (by omega) (by omega)) else (if h : i < 220335 then checkRangeFast_sound m5i_vst_chk_1643 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1644 (by omega) (by omega))))
                else
                  (if h : i < 221203 then (if h : i < 220856 then (if h : i < 220658 then checkRangeFast_sound m5i_vst_chk_1645 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1646 (by omega) (by omega)) else (if h : i < 221035 then checkRangeFast_sound m5i_vst_chk_1647 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1648 (by omega) (by omega))) else (if h : i < 221523 then (if h : i < 221374 then checkRangeFast_sound m5i_vst_chk_1649 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1650 (by omega) (by omega)) else (if h : i < 221702 then checkRangeFast_sound m5i_vst_chk_1651 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1652 (by omega) (by omega))))
              else
                if h : i < 223211 then
                  (if h : i < 222292 then (if h : i < 222005 then checkRangeFast_sound m5i_vst_chk_1653 (by omega) (by omega) else (if h : i < 222154 then checkRangeFast_sound m5i_vst_chk_1654 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1655 (by omega) (by omega))) else (if h : i < 222652 then (if h : i < 222470 then checkRangeFast_sound m5i_vst_chk_1656 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1657 (by omega) (by omega)) else (if h : i < 223063 then checkRangeFast_sound m5i_vst_chk_1658 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1659 (by omega) (by omega))))
                else
                  (if h : i < 223839 then (if h : i < 223571 then (if h : i < 223359 then checkRangeFast_sound m5i_vst_chk_1660 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1661 (by omega) (by omega)) else (if h : i < 223711 then checkRangeFast_sound m5i_vst_chk_1662 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1663 (by omega) (by omega))) else (if h : i < 224116 then (if h : i < 223979 then checkRangeFast_sound m5i_vst_chk_1664 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1665 (by omega) (by omega)) else (if h : i < 224271 then checkRangeFast_sound m5i_vst_chk_1666 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1667 (by omega) (by omega))))
      else
        if h : i < 243810 then
          if h : i < 233390 then
            if h : i < 228898 then
              if h : i < 226635 then
                if h : i < 225408 then
                  (if h : i < 224845 then (if h : i < 224558 then checkRangeFast_sound m5i_vst_chk_1668 (by omega) (by omega) else (if h : i < 224703 then checkRangeFast_sound m5i_vst_chk_1669 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1670 (by omega) (by omega))) else (if h : i < 225128 then (if h : i < 224992 then checkRangeFast_sound m5i_vst_chk_1671 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1672 (by omega) (by omega)) else (if h : i < 225263 then checkRangeFast_sound m5i_vst_chk_1673 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1674 (by omega) (by omega))))
                else
                  (if h : i < 226070 then (if h : i < 225588 then checkRangeFast_sound m5i_vst_chk_1675 (by omega) (by omega) else (if h : i < 225802 then checkRangeFast_sound m5i_vst_chk_1676 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1677 (by omega) (by omega))) else (if h : i < 226367 then (if h : i < 226214 then checkRangeFast_sound m5i_vst_chk_1678 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1679 (by omega) (by omega)) else (if h : i < 226502 then checkRangeFast_sound m5i_vst_chk_1680 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1681 (by omega) (by omega))))
              else
                if h : i < 227611 then
                  (if h : i < 227054 then (if h : i < 226763 then checkRangeFast_sound m5i_vst_chk_1682 (by omega) (by omega) else (if h : i < 226912 then checkRangeFast_sound m5i_vst_chk_1683 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1684 (by omega) (by omega))) else (if h : i < 227328 then (if h : i < 227187 then checkRangeFast_sound m5i_vst_chk_1685 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1686 (by omega) (by omega)) else (if h : i < 227461 then checkRangeFast_sound m5i_vst_chk_1687 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1688 (by omega) (by omega))))
                else
                  (if h : i < 228222 then (if h : i < 227892 then (if h : i < 227740 then checkRangeFast_sound m5i_vst_chk_1689 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1690 (by omega) (by omega)) else (if h : i < 228059 then checkRangeFast_sound m5i_vst_chk_1691 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1692 (by omega) (by omega))) else (if h : i < 228552 then (if h : i < 228392 then checkRangeFast_sound m5i_vst_chk_1693 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1694 (by omega) (by omega)) else (if h : i < 228736 then checkRangeFast_sound m5i_vst_chk_1695 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1696 (by omega) (by omega))))
            else
              if h : i < 231142 then
                if h : i < 230045 then
                  (if h : i < 229463 then (if h : i < 229172 then checkRangeFast_sound m5i_vst_chk_1697 (by omega) (by omega) else (if h : i < 229327 then checkRangeFast_sound m5i_vst_chk_1698 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1699 (by omega) (by omega))) else (if h : i < 229761 then (if h : i < 229603 then checkRangeFast_sound m5i_vst_chk_1700 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1701 (by omega) (by omega)) else (if h : i < 229904 then checkRangeFast_sound m5i_vst_chk_1702 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1703 (by omega) (by omega))))
                else
                  (if h : i < 230596 then (if h : i < 230305 then (if h : i < 230181 then checkRangeFast_sound m5i_vst_chk_1704 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1705 (by omega) (by omega)) else (if h : i < 230446 then checkRangeFast_sound m5i_vst_chk_1706 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1707 (by omega) (by omega))) else (if h : i < 230875 then (if h : i < 230740 then checkRangeFast_sound m5i_vst_chk_1708 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1709 (by omega) (by omega)) else (if h : i < 231009 then checkRangeFast_sound m5i_vst_chk_1710 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1711 (by omega) (by omega))))
              else
                if h : i < 232231 then
                  (if h : i < 231600 then (if h : i < 231292 then checkRangeFast_sound m5i_vst_chk_1712 (by omega) (by omega) else (if h : i < 231434 then checkRangeFast_sound m5i_vst_chk_1713 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1714 (by omega) (by omega))) else (if h : i < 231905 then (if h : i < 231753 then checkRangeFast_sound m5i_vst_chk_1715 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1716 (by omega) (by omega)) else (if h : i < 232070 then checkRangeFast_sound m5i_vst_chk_1717 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1718 (by omega) (by omega))))
                else
                  (if h : i < 232802 then (if h : i < 232517 then (if h : i < 232378 then checkRangeFast_sound m5i_vst_chk_1719 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1720 (by omega) (by omega)) else (if h : i < 232661 then checkRangeFast_sound m5i_vst_chk_1721 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1722 (by omega) (by omega))) else (if h : i < 233135 then (if h : i < 232964 then checkRangeFast_sound m5i_vst_chk_1723 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1724 (by omega) (by omega)) else (if h : i < 233282 then checkRangeFast_sound m5i_vst_chk_1725 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1726 (by omega) (by omega))))
          else
            if h : i < 238243 then
              if h : i < 235599 then
                if h : i < 234324 then
                  (if h : i < 233765 then (if h : i < 233525 then checkRangeFast_sound m5i_vst_chk_1727 (by omega) (by omega) else (if h : i < 233653 then checkRangeFast_sound m5i_vst_chk_1728 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1729 (by omega) (by omega))) else (if h : i < 234004 then (if h : i < 233888 then checkRangeFast_sound m5i_vst_chk_1730 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1731 (by omega) (by omega)) else (if h : i < 234166 then checkRangeFast_sound m5i_vst_chk_1732 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1733 (by omega) (by omega))))
                else
                  (if h : i < 235044 then (if h : i < 234759 then (if h : i < 234456 then checkRangeFast_sound m5i_vst_chk_1734 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1735 (by omega) (by omega)) else (if h : i < 234905 then checkRangeFast_sound m5i_vst_chk_1736 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1737 (by omega) (by omega))) else (if h : i < 235324 then (if h : i < 235180 then checkRangeFast_sound m5i_vst_chk_1738 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1739 (by omega) (by omega)) else (if h : i < 235468 then checkRangeFast_sound m5i_vst_chk_1740 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1741 (by omega) (by omega))))
              else
                if h : i < 236845 then
                  (if h : i < 235989 then (if h : i < 235705 then checkRangeFast_sound m5i_vst_chk_1742 (by omega) (by omega) else (if h : i < 235857 then checkRangeFast_sound m5i_vst_chk_1743 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1744 (by omega) (by omega))) else (if h : i < 236299 then (if h : i < 236137 then checkRangeFast_sound m5i_vst_chk_1745 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1746 (by omega) (by omega)) else (if h : i < 236477 then checkRangeFast_sound m5i_vst_chk_1747 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1748 (by omega) (by omega))))
                else
                  (if h : i < 237514 then (if h : i < 237177 then (if h : i < 236986 then checkRangeFast_sound m5i_vst_chk_1749 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1750 (by omega) (by omega)) else (if h : i < 237330 then checkRangeFast_sound m5i_vst_chk_1751 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1752 (by omega) (by omega))) else (if h : i < 237906 then (if h : i < 237700 then checkRangeFast_sound m5i_vst_chk_1753 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1754 (by omega) (by omega)) else (if h : i < 238081 then checkRangeFast_sound m5i_vst_chk_1755 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1756 (by omega) (by omega))))
            else
              if h : i < 240901 then
                if h : i < 239574 then
                  (if h : i < 238854 then (if h : i < 238512 then checkRangeFast_sound m5i_vst_chk_1757 (by omega) (by omega) else (if h : i < 238684 then checkRangeFast_sound m5i_vst_chk_1758 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1759 (by omega) (by omega))) else (if h : i < 239259 then (if h : i < 239103 then checkRangeFast_sound m5i_vst_chk_1760 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1761 (by omega) (by omega)) else (if h : i < 239427 then checkRangeFast_sound m5i_vst_chk_1762 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1763 (by omega) (by omega))))
                else
                  (if h : i < 240237 then (if h : i < 239919 then (if h : i < 239771 then checkRangeFast_sound m5i_vst_chk_1764 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1765 (by omega) (by omega)) else (if h : i < 240075 then checkRangeFast_sound m5i_vst_chk_1766 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1767 (by omega) (by omega))) else (if h : i < 240586 then (if h : i < 240420 then checkRangeFast_sound m5i_vst_chk_1768 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1769 (by omega) (by omega)) else (if h : i < 240744 then checkRangeFast_sound m5i_vst_chk_1770 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1771 (by omega) (by omega))))
              else
                if h : i < 242228 then
                  (if h : i < 241574 then (if h : i < 241223 then checkRangeFast_sound m5i_vst_chk_1772 (by omega) (by omega) else (if h : i < 241365 then checkRangeFast_sound m5i_vst_chk_1773 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1774 (by omega) (by omega))) else (if h : i < 241878 then (if h : i < 241729 then checkRangeFast_sound m5i_vst_chk_1775 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1776 (by omega) (by omega)) else (if h : i < 242043 then checkRangeFast_sound m5i_vst_chk_1777 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1778 (by omega) (by omega))))
                else
                  (if h : i < 243105 then (if h : i < 242551 then (if h : i < 242389 then checkRangeFast_sound m5i_vst_chk_1779 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1780 (by omega) (by omega)) else (if h : i < 242729 then checkRangeFast_sound m5i_vst_chk_1781 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1782 (by omega) (by omega))) else (if h : i < 243514 then (if h : i < 243266 then checkRangeFast_sound m5i_vst_chk_1783 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1784 (by omega) (by omega)) else (if h : i < 243657 then checkRangeFast_sound m5i_vst_chk_1785 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1786 (by omega) (by omega))))
        else
          if h : i < 254407 then
            if h : i < 249077 then
              if h : i < 246366 then
                if h : i < 245160 then
                  (if h : i < 244314 then (if h : i < 243989 then checkRangeFast_sound m5i_vst_chk_1787 (by omega) (by omega) else (if h : i < 244149 then checkRangeFast_sound m5i_vst_chk_1788 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1789 (by omega) (by omega))) else (if h : i < 244729 then (if h : i < 244579 then checkRangeFast_sound m5i_vst_chk_1790 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1791 (by omega) (by omega)) else (if h : i < 244899 then checkRangeFast_sound m5i_vst_chk_1792 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1793 (by omega) (by omega))))
                else
                  (if h : i < 245788 then (if h : i < 245498 then (if h : i < 245347 then checkRangeFast_sound m5i_vst_chk_1794 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1795 (by omega) (by omega)) else (if h : i < 245655 then checkRangeFast_sound m5i_vst_chk_1796 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1797 (by omega) (by omega))) else (if h : i < 246070 then (if h : i < 245930 then checkRangeFast_sound m5i_vst_chk_1798 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1799 (by omega) (by omega)) else (if h : i < 246216 then checkRangeFast_sound m5i_vst_chk_1800 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1801 (by omega) (by omega))))
              else
                if h : i < 247625 then
                  (if h : i < 246990 then (if h : i < 246513 then checkRangeFast_sound m5i_vst_chk_1802 (by omega) (by omega) else (if h : i < 246843 then checkRangeFast_sound m5i_vst_chk_1803 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1804 (by omega) (by omega))) else (if h : i < 247317 then (if h : i < 247156 then checkRangeFast_sound m5i_vst_chk_1805 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1806 (by omega) (by omega)) else (if h : i < 247456 then checkRangeFast_sound m5i_vst_chk_1807 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1808 (by omega) (by omega))))
                else
                  (if h : i < 248290 then (if h : i < 247926 then (if h : i < 247777 then checkRangeFast_sound m5i_vst_chk_1809 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1810 (by omega) (by omega)) else (if h : i < 248104 then checkRangeFast_sound m5i_vst_chk_1811 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1812 (by omega) (by omega))) else (if h : i < 248607 then (if h : i < 248430 then checkRangeFast_sound m5i_vst_chk_1813 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1814 (by omega) (by omega)) else (if h : i < 248783 then checkRangeFast_sound m5i_vst_chk_1815 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1816 (by omega) (by omega))))
            else
              if h : i < 251658 then
                if h : i < 250353 then
                  (if h : i < 249601 then (if h : i < 249269 then checkRangeFast_sound m5i_vst_chk_1817 (by omega) (by omega) else (if h : i < 249429 then checkRangeFast_sound m5i_vst_chk_1818 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1819 (by omega) (by omega))) else (if h : i < 249915 then (if h : i < 249760 then checkRangeFast_sound m5i_vst_chk_1820 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1821 (by omega) (by omega)) else (if h : i < 250173 then checkRangeFast_sound m5i_vst_chk_1822 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1823 (by omega) (by omega))))
                else
                  (if h : i < 250964 then (if h : i < 250661 then (if h : i < 250496 then checkRangeFast_sound m5i_vst_chk_1824 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1825 (by omega) (by omega)) else (if h : i < 250821 then checkRangeFast_sound m5i_vst_chk_1826 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1827 (by omega) (by omega))) else (if h : i < 251265 then (if h : i < 251105 then checkRangeFast_sound m5i_vst_chk_1828 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1829 (by omega) (by omega)) else (if h : i < 251420 then checkRangeFast_sound m5i_vst_chk_1830 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1831 (by omega) (by omega))))
              else
                if h : i < 252819 then
                  (if h : i < 252084 then (if h : i < 251793 then checkRangeFast_sound m5i_vst_chk_1832 (by omega) (by omega) else (if h : i < 251939 then checkRangeFast_sound m5i_vst_chk_1833 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1834 (by omega) (by omega))) else (if h : i < 252474 then (if h : i < 252318 then checkRangeFast_sound m5i_vst_chk_1835 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1836 (by omega) (by omega)) else (if h : i < 252651 then checkRangeFast_sound m5i_vst_chk_1837 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1838 (by omega) (by omega))))
                else
                  (if h : i < 253633 then (if h : i < 253302 then (if h : i < 253137 then checkRangeFast_sound m5i_vst_chk_1839 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1840 (by omega) (by omega)) else (if h : i < 253488 then checkRangeFast_sound m5i_vst_chk_1841 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1842 (by omega) (by omega))) else (if h : i < 254094 then (if h : i < 253861 then checkRangeFast_sound m5i_vst_chk_1843 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1844 (by omega) (by omega)) else (if h : i < 254232 then checkRangeFast_sound m5i_vst_chk_1845 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1846 (by omega) (by omega))))
          else
            if h : i < 260075 then
              if h : i < 257220 then
                if h : i < 255645 then
                  (if h : i < 254877 then (if h : i < 254567 then checkRangeFast_sound m5i_vst_chk_1847 (by omega) (by omega) else (if h : i < 254727 then checkRangeFast_sound m5i_vst_chk_1848 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1849 (by omega) (by omega))) else (if h : i < 255289 then (if h : i < 255148 then checkRangeFast_sound m5i_vst_chk_1850 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1851 (by omega) (by omega)) else (if h : i < 255458 then checkRangeFast_sound m5i_vst_chk_1852 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1853 (by omega) (by omega))))
                else
                  (if h : i < 256348 then (if h : i < 255946 then (if h : i < 255803 then checkRangeFast_sound m5i_vst_chk_1854 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1855 (by omega) (by omega)) else (if h : i < 256182 then checkRangeFast_sound m5i_vst_chk_1856 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1857 (by omega) (by omega))) else (if h : i < 256749 then (if h : i < 256574 then checkRangeFast_sound m5i_vst_chk_1858 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1859 (by omega) (by omega)) else (if h : i < 256926 then checkRangeFast_sound m5i_vst_chk_1860 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1861 (by omega) (by omega))))
              else
                if h : i < 258664 then
                  (if h : i < 257824 then (if h : i < 257393 then checkRangeFast_sound m5i_vst_chk_1862 (by omega) (by omega) else (if h : i < 257564 then checkRangeFast_sound m5i_vst_chk_1863 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1864 (by omega) (by omega))) else (if h : i < 258168 then (if h : i < 257992 then checkRangeFast_sound m5i_vst_chk_1865 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1866 (by omega) (by omega)) else (if h : i < 258491 then checkRangeFast_sound m5i_vst_chk_1867 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1868 (by omega) (by omega))))
                else
                  (if h : i < 259401 then (if h : i < 258972 then (if h : i < 258824 then checkRangeFast_sound m5i_vst_chk_1869 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1870 (by omega) (by omega)) else (if h : i < 259233 then checkRangeFast_sound m5i_vst_chk_1871 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1872 (by omega) (by omega))) else (if h : i < 259734 then (if h : i < 259557 then checkRangeFast_sound m5i_vst_chk_1873 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1874 (by omega) (by omega)) else (if h : i < 259907 then checkRangeFast_sound m5i_vst_chk_1875 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1876 (by omega) (by omega))))
            else
              if h : i < 263094 then
                if h : i < 261498 then
                  (if h : i < 260793 then (if h : i < 260222 then checkRangeFast_sound m5i_vst_chk_1877 (by omega) (by omega) else (if h : i < 260395 then checkRangeFast_sound m5i_vst_chk_1878 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1879 (by omega) (by omega))) else (if h : i < 261154 then (if h : i < 260974 then checkRangeFast_sound m5i_vst_chk_1880 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1881 (by omega) (by omega)) else (if h : i < 261321 then checkRangeFast_sound m5i_vst_chk_1882 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1883 (by omega) (by omega))))
                else
                  (if h : i < 262396 then (if h : i < 262052 then (if h : i < 261663 then checkRangeFast_sound m5i_vst_chk_1884 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1885 (by omega) (by omega)) else (if h : i < 262231 then checkRangeFast_sound m5i_vst_chk_1886 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1887 (by omega) (by omega))) else (if h : i < 262731 then (if h : i < 262567 then checkRangeFast_sound m5i_vst_chk_1888 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1889 (by omega) (by omega)) else (if h : i < 262916 then checkRangeFast_sound m5i_vst_chk_1890 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1891 (by omega) (by omega))))
              else
                if h : i < 264605 then
                  (if h : i < 263868 then (if h : i < 263517 then checkRangeFast_sound m5i_vst_chk_1892 (by omega) (by omega) else (if h : i < 263684 then checkRangeFast_sound m5i_vst_chk_1893 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1894 (by omega) (by omega))) else (if h : i < 264305 then (if h : i < 264035 then checkRangeFast_sound m5i_vst_chk_1895 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1896 (by omega) (by omega)) else (if h : i < 264464 then checkRangeFast_sound m5i_vst_chk_1897 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1898 (by omega) (by omega))))
                else
                  (if h : i < 265291 then (if h : i < 264943 then (if h : i < 264771 then checkRangeFast_sound m5i_vst_chk_1899 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1900 (by omega) (by omega)) else (if h : i < 265119 then checkRangeFast_sound m5i_vst_chk_1901 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1902 (by omega) (by omega))) else (if h : i < 265821 then (if h : i < 265461 then checkRangeFast_sound m5i_vst_chk_1903 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1904 (by omega) (by omega)) else (if h : i < 265971 then checkRangeFast_sound m5i_vst_chk_1905 (by omega) (by omega) else checkRangeFast_sound m5i_vst_chk_1906 (by omega) (by omega))))

private theorem m5i_pe_all : ∀ i < 70796, (checkPEdgeByVStepAt m5i_Mv m5i_pools m5i_vStep m5i_peByP1) i = true := fun i hi =>
  if h : i < 33064 then
    if h : i < 15103 then
      if h : i < 8584 then
        if h : i < 4465 then
          if h : i < 2706 then
            if h : i < 1553 then
              if h : i < 771 then
                (if h : i < 307 then (if h : i < 84 then checkRangeFast_sound m5i_pe_chk_0 (by omega) (by omega) else (if h : i < 201 then checkRangeFast_sound m5i_pe_chk_1 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_2 (by omega) (by omega))) else (if h : i < 537 then (if h : i < 397 then checkRangeFast_sound m5i_pe_chk_3 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_4 (by omega) (by omega)) else (if h : i < 635 then checkRangeFast_sound m5i_pe_chk_5 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_6 (by omega) (by omega))))
              else
                (if h : i < 1151 then (if h : i < 907 then checkRangeFast_sound m5i_pe_chk_7 (by omega) (by omega) else (if h : i < 1038 then checkRangeFast_sound m5i_pe_chk_8 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_9 (by omega) (by omega))) else (if h : i < 1365 then (if h : i < 1247 then checkRangeFast_sound m5i_pe_chk_10 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_11 (by omega) (by omega)) else (if h : i < 1470 then checkRangeFast_sound m5i_pe_chk_12 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_13 (by omega) (by omega))))
            else
              if h : i < 2154 then
                (if h : i < 1841 then (if h : i < 1643 then checkRangeFast_sound m5i_pe_chk_14 (by omega) (by omega) else (if h : i < 1753 then checkRangeFast_sound m5i_pe_chk_15 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_16 (by omega) (by omega))) else (if h : i < 1967 then (if h : i < 1905 then checkRangeFast_sound m5i_pe_chk_17 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_18 (by omega) (by omega)) else (if h : i < 2082 then checkRangeFast_sound m5i_pe_chk_19 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_20 (by omega) (by omega))))
              else
                (if h : i < 2408 then (if h : i < 2283 then (if h : i < 2228 then checkRangeFast_sound m5i_pe_chk_21 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_22 (by omega) (by omega)) else (if h : i < 2343 then checkRangeFast_sound m5i_pe_chk_23 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_24 (by omega) (by omega))) else (if h : i < 2579 then (if h : i < 2513 then checkRangeFast_sound m5i_pe_chk_25 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_26 (by omega) (by omega)) else (if h : i < 2651 then checkRangeFast_sound m5i_pe_chk_27 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_28 (by omega) (by omega))))
          else
            if h : i < 3644 then
              if h : i < 3158 then
                (if h : i < 2890 then (if h : i < 2765 then checkRangeFast_sound m5i_pe_chk_29 (by omega) (by omega) else (if h : i < 2812 then checkRangeFast_sound m5i_pe_chk_30 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_31 (by omega) (by omega))) else (if h : i < 3038 then (if h : i < 2974 then checkRangeFast_sound m5i_pe_chk_32 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_33 (by omega) (by omega)) else (if h : i < 3102 then checkRangeFast_sound m5i_pe_chk_34 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_35 (by omega) (by omega))))
              else
                (if h : i < 3395 then (if h : i < 3252 then (if h : i < 3205 then checkRangeFast_sound m5i_pe_chk_36 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_37 (by omega) (by omega)) else (if h : i < 3305 then checkRangeFast_sound m5i_pe_chk_38 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_39 (by omega) (by omega))) else (if h : i < 3536 then (if h : i < 3478 then checkRangeFast_sound m5i_pe_chk_40 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_41 (by omega) (by omega)) else (if h : i < 3595 then checkRangeFast_sound m5i_pe_chk_42 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_43 (by omega) (by omega))))
            else
              if h : i < 4035 then
                (if h : i < 3782 then (if h : i < 3687 then checkRangeFast_sound m5i_pe_chk_44 (by omega) (by omega) else (if h : i < 3731 then checkRangeFast_sound m5i_pe_chk_45 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_46 (by omega) (by omega))) else (if h : i < 3926 then (if h : i < 3860 then checkRangeFast_sound m5i_pe_chk_47 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_48 (by omega) (by omega)) else (if h : i < 3974 then checkRangeFast_sound m5i_pe_chk_49 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_50 (by omega) (by omega))))
              else
                (if h : i < 4231 then (if h : i < 4126 then (if h : i < 4081 then checkRangeFast_sound m5i_pe_chk_51 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_52 (by omega) (by omega)) else (if h : i < 4173 then checkRangeFast_sound m5i_pe_chk_53 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_54 (by omega) (by omega))) else (if h : i < 4360 then (if h : i < 4297 then checkRangeFast_sound m5i_pe_chk_55 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_56 (by omega) (by omega)) else (if h : i < 4407 then checkRangeFast_sound m5i_pe_chk_57 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_58 (by omega) (by omega))))
        else
          if h : i < 6178 then
            if h : i < 5280 then
              if h : i < 4828 then
                (if h : i < 4607 then (if h : i < 4514 then checkRangeFast_sound m5i_pe_chk_59 (by omega) (by omega) else (if h : i < 4560 then checkRangeFast_sound m5i_pe_chk_60 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_61 (by omega) (by omega))) else (if h : i < 4730 then (if h : i < 4668 then checkRangeFast_sound m5i_pe_chk_62 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_63 (by omega) (by omega)) else (if h : i < 4785 then checkRangeFast_sound m5i_pe_chk_64 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_65 (by omega) (by omega))))
              else
                (if h : i < 5034 then (if h : i < 4932 then (if h : i < 4885 then checkRangeFast_sound m5i_pe_chk_66 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_67 (by omega) (by omega)) else (if h : i < 4979 then checkRangeFast_sound m5i_pe_chk_68 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_69 (by omega) (by omega))) else (if h : i < 5175 then (if h : i < 5114 then checkRangeFast_sound m5i_pe_chk_70 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_71 (by omega) (by omega)) else (if h : i < 5227 then checkRangeFast_sound m5i_pe_chk_72 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_73 (by omega) (by omega))))
            else
              if h : i < 5692 then
                (if h : i < 5437 then (if h : i < 5335 then checkRangeFast_sound m5i_pe_chk_74 (by omega) (by omega) else (if h : i < 5388 then checkRangeFast_sound m5i_pe_chk_75 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_76 (by omega) (by omega))) else (if h : i < 5582 then (if h : i < 5508 then checkRangeFast_sound m5i_pe_chk_77 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_78 (by omega) (by omega)) else (if h : i < 5635 then checkRangeFast_sound m5i_pe_chk_79 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_80 (by omega) (by omega))))
              else
                (if h : i < 5924 then (if h : i < 5802 then (if h : i < 5746 then checkRangeFast_sound m5i_pe_chk_81 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_82 (by omega) (by omega)) else (if h : i < 5854 then checkRangeFast_sound m5i_pe_chk_83 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_84 (by omega) (by omega))) else (if h : i < 6052 then (if h : i < 5997 then checkRangeFast_sound m5i_pe_chk_85 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_86 (by omega) (by omega)) else (if h : i < 6115 then checkRangeFast_sound m5i_pe_chk_87 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_88 (by omega) (by omega))))
          else
            if h : i < 7392 then
              if h : i < 6690 then
                (if h : i < 6397 then (if h : i < 6247 then checkRangeFast_sound m5i_pe_chk_89 (by omega) (by omega) else (if h : i < 6335 then checkRangeFast_sound m5i_pe_chk_90 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_91 (by omega) (by omega))) else (if h : i < 6530 then (if h : i < 6464 then checkRangeFast_sound m5i_pe_chk_92 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_93 (by omega) (by omega)) else (if h : i < 6625 then checkRangeFast_sound m5i_pe_chk_94 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_95 (by omega) (by omega))))
              else
                (if h : i < 7051 then (if h : i < 6871 then (if h : i < 6761 then checkRangeFast_sound m5i_pe_chk_96 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_97 (by omega) (by omega)) else (if h : i < 6944 then checkRangeFast_sound m5i_pe_chk_98 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_99 (by omega) (by omega))) else (if h : i < 7316 then (if h : i < 7248 then checkRangeFast_sound m5i_pe_chk_100 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_101 (by omega) (by omega)) else (if h : i < 7356 then checkRangeFast_sound m5i_pe_chk_102 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_103 (by omega) (by omega))))
            else
              if h : i < 7779 then
                (if h : i < 7478 then (if h : i < 7424 then checkRangeFast_sound m5i_pe_chk_104 (by omega) (by omega) else (if h : i < 7448 then checkRangeFast_sound m5i_pe_chk_105 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_106 (by omega) (by omega))) else (if h : i < 7590 then (if h : i < 7542 then checkRangeFast_sound m5i_pe_chk_107 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_108 (by omega) (by omega)) else (if h : i < 7669 then checkRangeFast_sound m5i_pe_chk_109 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_110 (by omega) (by omega))))
              else
                (if h : i < 8148 then (if h : i < 7932 then (if h : i < 7860 then checkRangeFast_sound m5i_pe_chk_111 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_112 (by omega) (by omega)) else (if h : i < 8038 then checkRangeFast_sound m5i_pe_chk_113 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_114 (by omega) (by omega))) else (if h : i < 8312 then (if h : i < 8241 then checkRangeFast_sound m5i_pe_chk_115 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_116 (by omega) (by omega)) else (if h : i < 8458 then checkRangeFast_sound m5i_pe_chk_117 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_118 (by omega) (by omega))))
      else
        if h : i < 11966 then
          if h : i < 10590 then
            if h : i < 9784 then
              if h : i < 9251 then
                (if h : i < 8908 then (if h : i < 8693 then checkRangeFast_sound m5i_pe_chk_119 (by omega) (by omega) else (if h : i < 8810 then checkRangeFast_sound m5i_pe_chk_120 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_121 (by omega) (by omega))) else (if h : i < 9085 then (if h : i < 8988 then checkRangeFast_sound m5i_pe_chk_122 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_123 (by omega) (by omega)) else (if h : i < 9181 then checkRangeFast_sound m5i_pe_chk_124 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_125 (by omega) (by omega))))
              else
                (if h : i < 9547 then (if h : i < 9386 then (if h : i < 9335 then checkRangeFast_sound m5i_pe_chk_126 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_127 (by omega) (by omega)) else (if h : i < 9474 then checkRangeFast_sound m5i_pe_chk_128 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_129 (by omega) (by omega))) else (if h : i < 9677 then (if h : i < 9624 then checkRangeFast_sound m5i_pe_chk_130 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_131 (by omega) (by omega)) else (if h : i < 9742 then checkRangeFast_sound m5i_pe_chk_132 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_133 (by omega) (by omega))))
            else
              if h : i < 10184 then
                (if h : i < 9980 then (if h : i < 9850 then checkRangeFast_sound m5i_pe_chk_134 (by omega) (by omega) else (if h : i < 9918 then checkRangeFast_sound m5i_pe_chk_135 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_136 (by omega) (by omega))) else (if h : i < 10086 then (if h : i < 10039 then checkRangeFast_sound m5i_pe_chk_137 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_138 (by omega) (by omega)) else (if h : i < 10141 then checkRangeFast_sound m5i_pe_chk_139 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_140 (by omega) (by omega))))
              else
                (if h : i < 10404 then (if h : i < 10292 then (if h : i < 10224 then checkRangeFast_sound m5i_pe_chk_141 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_142 (by omega) (by omega)) else (if h : i < 10347 then checkRangeFast_sound m5i_pe_chk_143 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_144 (by omega) (by omega))) else (if h : i < 10499 then (if h : i < 10455 then checkRangeFast_sound m5i_pe_chk_145 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_146 (by omega) (by omega)) else (if h : i < 10545 then checkRangeFast_sound m5i_pe_chk_147 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_148 (by omega) (by omega))))
          else
            if h : i < 11308 then
              if h : i < 10930 then
                (if h : i < 10746 then (if h : i < 10628 then checkRangeFast_sound m5i_pe_chk_149 (by omega) (by omega) else (if h : i < 10682 then checkRangeFast_sound m5i_pe_chk_150 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_151 (by omega) (by omega))) else (if h : i < 10846 then (if h : i < 10797 then checkRangeFast_sound m5i_pe_chk_152 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_153 (by omega) (by omega)) else (if h : i < 10889 then checkRangeFast_sound m5i_pe_chk_154 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_155 (by omega) (by omega))))
              else
                (if h : i < 11102 then (if h : i < 11014 then (if h : i < 10972 then checkRangeFast_sound m5i_pe_chk_156 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_157 (by omega) (by omega)) else (if h : i < 11046 then checkRangeFast_sound m5i_pe_chk_158 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_159 (by omega) (by omega))) else (if h : i < 11206 then (if h : i < 11166 then checkRangeFast_sound m5i_pe_chk_160 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_161 (by omega) (by omega)) else (if h : i < 11263 then checkRangeFast_sound m5i_pe_chk_162 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_163 (by omega) (by omega))))
            else
              if h : i < 11619 then
                (if h : i < 11431 then (if h : i < 11349 then checkRangeFast_sound m5i_pe_chk_164 (by omega) (by omega) else (if h : i < 11389 then checkRangeFast_sound m5i_pe_chk_165 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_166 (by omega) (by omega))) else (if h : i < 11530 then (if h : i < 11464 then checkRangeFast_sound m5i_pe_chk_167 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_168 (by omega) (by omega)) else (if h : i < 11575 then checkRangeFast_sound m5i_pe_chk_169 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_170 (by omega) (by omega))))
              else
                (if h : i < 11787 then (if h : i < 11716 then (if h : i < 11673 then checkRangeFast_sound m5i_pe_chk_171 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_172 (by omega) (by omega)) else (if h : i < 11756 then checkRangeFast_sound m5i_pe_chk_173 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_174 (by omega) (by omega))) else (if h : i < 11860 then (if h : i < 11827 then checkRangeFast_sound m5i_pe_chk_175 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_176 (by omega) (by omega)) else (if h : i < 11914 then checkRangeFast_sound m5i_pe_chk_177 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_178 (by omega) (by omega))))
        else
          if h : i < 13335 then
            if h : i < 12632 then
              if h : i < 12268 then
                (if h : i < 12110 then (if h : i < 12008 then checkRangeFast_sound m5i_pe_chk_179 (by omega) (by omega) else (if h : i < 12061 then checkRangeFast_sound m5i_pe_chk_180 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_181 (by omega) (by omega))) else (if h : i < 12192 then (if h : i < 12152 then checkRangeFast_sound m5i_pe_chk_182 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_183 (by omega) (by omega)) else (if h : i < 12234 then checkRangeFast_sound m5i_pe_chk_184 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_185 (by omega) (by omega))))
              else
                (if h : i < 12464 then (if h : i < 12368 then (if h : i < 12333 then checkRangeFast_sound m5i_pe_chk_186 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_187 (by omega) (by omega)) else (if h : i < 12412 then checkRangeFast_sound m5i_pe_chk_188 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_189 (by omega) (by omega))) else (if h : i < 12546 then (if h : i < 12507 then checkRangeFast_sound m5i_pe_chk_190 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_191 (by omega) (by omega)) else (if h : i < 12588 then checkRangeFast_sound m5i_pe_chk_192 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_193 (by omega) (by omega))))
            else
              if h : i < 12953 then
                (if h : i < 12774 then (if h : i < 12667 then checkRangeFast_sound m5i_pe_chk_194 (by omega) (by omega) else (if h : i < 12737 then checkRangeFast_sound m5i_pe_chk_195 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_196 (by omega) (by omega))) else (if h : i < 12874 then (if h : i < 12825 then checkRangeFast_sound m5i_pe_chk_197 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_198 (by omega) (by omega)) else (if h : i < 12915 then checkRangeFast_sound m5i_pe_chk_199 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_200 (by omega) (by omega))))
              else
                (if h : i < 13139 then (if h : i < 13035 then (if h : i < 12998 then checkRangeFast_sound m5i_pe_chk_201 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_202 (by omega) (by omega)) else (if h : i < 13097 then checkRangeFast_sound m5i_pe_chk_203 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_204 (by omega) (by omega))) else (if h : i < 13242 then (if h : i < 13199 then checkRangeFast_sound m5i_pe_chk_205 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_206 (by omega) (by omega)) else (if h : i < 13289 then checkRangeFast_sound m5i_pe_chk_207 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_208 (by omega) (by omega))))
          else
            if h : i < 14139 then
              if h : i < 13691 then
                (if h : i < 13466 then (if h : i < 13378 then checkRangeFast_sound m5i_pe_chk_209 (by omega) (by omega) else (if h : i < 13427 then checkRangeFast_sound m5i_pe_chk_210 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_211 (by omega) (by omega))) else (if h : i < 13584 then (if h : i < 13520 then checkRangeFast_sound m5i_pe_chk_212 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_213 (by omega) (by omega)) else (if h : i < 13632 then checkRangeFast_sound m5i_pe_chk_214 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_215 (by omega) (by omega))))
              else
                (if h : i < 13898 then (if h : i < 13795 then (if h : i < 13747 then checkRangeFast_sound m5i_pe_chk_216 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_217 (by omega) (by omega)) else (if h : i < 13842 then checkRangeFast_sound m5i_pe_chk_218 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_219 (by omega) (by omega))) else (if h : i < 14012 then (if h : i < 13943 then checkRangeFast_sound m5i_pe_chk_220 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_221 (by omega) (by omega)) else (if h : i < 14091 then checkRangeFast_sound m5i_pe_chk_222 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_223 (by omega) (by omega))))
            else
              if h : i < 14665 then
                (if h : i < 14361 then (if h : i < 14201 then checkRangeFast_sound m5i_pe_chk_224 (by omega) (by omega) else (if h : i < 14268 then checkRangeFast_sound m5i_pe_chk_225 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_226 (by omega) (by omega))) else (if h : i < 14481 then (if h : i < 14423 then checkRangeFast_sound m5i_pe_chk_227 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_228 (by omega) (by omega)) else (if h : i < 14574 then checkRangeFast_sound m5i_pe_chk_229 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_230 (by omega) (by omega))))
              else
                (if h : i < 14990 then (if h : i < 14911 then (if h : i < 14858 then checkRangeFast_sound m5i_pe_chk_231 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_232 (by omega) (by omega)) else (if h : i < 14956 then checkRangeFast_sound m5i_pe_chk_233 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_234 (by omega) (by omega))) else (if h : i < 15049 then (if h : i < 15020 then checkRangeFast_sound m5i_pe_chk_235 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_236 (by omega) (by omega)) else (if h : i < 15076 then checkRangeFast_sound m5i_pe_chk_237 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_238 (by omega) (by omega))))
    else
      if h : i < 22236 then
        if h : i < 18978 then
          if h : i < 17596 then
            if h : i < 16561 then
              if h : i < 15739 then
                (if h : i < 15315 then (if h : i < 15155 then checkRangeFast_sound m5i_pe_chk_239 (by omega) (by omega) else (if h : i < 15215 then checkRangeFast_sound m5i_pe_chk_240 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_241 (by omega) (by omega))) else (if h : i < 15512 then (if h : i < 15413 then checkRangeFast_sound m5i_pe_chk_242 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_243 (by omega) (by omega)) else (if h : i < 15634 then checkRangeFast_sound m5i_pe_chk_244 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_245 (by omega) (by omega))))
              else
                (if h : i < 16132 then (if h : i < 15848 then checkRangeFast_sound m5i_pe_chk_246 (by omega) (by omega) else (if h : i < 16000 then checkRangeFast_sound m5i_pe_chk_247 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_248 (by omega) (by omega))) else (if h : i < 16362 then (if h : i < 16256 then checkRangeFast_sound m5i_pe_chk_249 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_250 (by omega) (by omega)) else (if h : i < 16460 then checkRangeFast_sound m5i_pe_chk_251 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_252 (by omega) (by omega))))
            else
              if h : i < 17124 then
                (if h : i < 16822 then (if h : i < 16648 then checkRangeFast_sound m5i_pe_chk_253 (by omega) (by omega) else (if h : i < 16722 then checkRangeFast_sound m5i_pe_chk_254 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_255 (by omega) (by omega))) else (if h : i < 16986 then (if h : i < 16910 then checkRangeFast_sound m5i_pe_chk_256 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_257 (by omega) (by omega)) else (if h : i < 17046 then checkRangeFast_sound m5i_pe_chk_258 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_259 (by omega) (by omega))))
              else
                (if h : i < 17379 then (if h : i < 17253 then (if h : i < 17190 then checkRangeFast_sound m5i_pe_chk_260 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_261 (by omega) (by omega)) else (if h : i < 17314 then checkRangeFast_sound m5i_pe_chk_262 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_263 (by omega) (by omega))) else (if h : i < 17477 then (if h : i < 17425 then checkRangeFast_sound m5i_pe_chk_264 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_265 (by omega) (by omega)) else (if h : i < 17548 then checkRangeFast_sound m5i_pe_chk_266 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_267 (by omega) (by omega))))
          else
            if h : i < 18324 then
              if h : i < 17950 then
                (if h : i < 17754 then (if h : i < 17648 then checkRangeFast_sound m5i_pe_chk_268 (by omega) (by omega) else (if h : i < 17697 then checkRangeFast_sound m5i_pe_chk_269 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_270 (by omega) (by omega))) else (if h : i < 17835 then (if h : i < 17798 then checkRangeFast_sound m5i_pe_chk_271 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_272 (by omega) (by omega)) else (if h : i < 17902 then checkRangeFast_sound m5i_pe_chk_273 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_274 (by omega) (by omega))))
              else
                (if h : i < 18134 then (if h : i < 18044 then (if h : i < 17996 then checkRangeFast_sound m5i_pe_chk_275 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_276 (by omega) (by omega)) else (if h : i < 18088 then checkRangeFast_sound m5i_pe_chk_277 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_278 (by omega) (by omega))) else (if h : i < 18211 then (if h : i < 18178 then checkRangeFast_sound m5i_pe_chk_279 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_280 (by omega) (by omega)) else (if h : i < 18267 then checkRangeFast_sound m5i_pe_chk_281 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_282 (by omega) (by omega))))
            else
              if h : i < 18629 then
                (if h : i < 18453 then (if h : i < 18366 then checkRangeFast_sound m5i_pe_chk_283 (by omega) (by omega) else (if h : i < 18407 then checkRangeFast_sound m5i_pe_chk_284 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_285 (by omega) (by omega))) else (if h : i < 18548 then (if h : i < 18498 then checkRangeFast_sound m5i_pe_chk_286 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_287 (by omega) (by omega)) else (if h : i < 18587 then checkRangeFast_sound m5i_pe_chk_288 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_289 (by omega) (by omega))))
              else
                (if h : i < 18817 then (if h : i < 18730 then (if h : i < 18690 then checkRangeFast_sound m5i_pe_chk_290 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_291 (by omega) (by omega)) else (if h : i < 18769 then checkRangeFast_sound m5i_pe_chk_292 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_293 (by omega) (by omega))) else (if h : i < 18900 then (if h : i < 18855 then checkRangeFast_sound m5i_pe_chk_294 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_295 (by omega) (by omega)) else (if h : i < 18943 then checkRangeFast_sound m5i_pe_chk_296 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_297 (by omega) (by omega))))
        else
          if h : i < 20312 then
            if h : i < 19627 then
              if h : i < 19293 then
                (if h : i < 19117 then (if h : i < 19035 then checkRangeFast_sound m5i_pe_chk_298 (by omega) (by omega) else (if h : i < 19078 then checkRangeFast_sound m5i_pe_chk_299 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_300 (by omega) (by omega))) else (if h : i < 19201 then (if h : i < 19162 then checkRangeFast_sound m5i_pe_chk_301 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_302 (by omega) (by omega)) else (if h : i < 19243 then checkRangeFast_sound m5i_pe_chk_303 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_304 (by omega) (by omega))))
              else
                (if h : i < 19462 then (if h : i < 19371 then (if h : i < 19328 then checkRangeFast_sound m5i_pe_chk_305 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_306 (by omega) (by omega)) else (if h : i < 19422 then checkRangeFast_sound m5i_pe_chk_307 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_308 (by omega) (by omega))) else (if h : i < 19545 then (if h : i < 19498 then checkRangeFast_sound m5i_pe_chk_309 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_310 (by omega) (by omega)) else (if h : i < 19580 then checkRangeFast_sound m5i_pe_chk_311 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_312 (by omega) (by omega))))
            else
              if h : i < 19947 then
                (if h : i < 19768 then (if h : i < 19673 then checkRangeFast_sound m5i_pe_chk_313 (by omega) (by omega) else (if h : i < 19704 then checkRangeFast_sound m5i_pe_chk_314 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_315 (by omega) (by omega))) else (if h : i < 19852 then (if h : i < 19814 then checkRangeFast_sound m5i_pe_chk_316 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_317 (by omega) (by omega)) else (if h : i < 19904 then checkRangeFast_sound m5i_pe_chk_318 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_319 (by omega) (by omega))))
              else
                (if h : i < 20126 then (if h : i < 20039 then (if h : i < 20003 then checkRangeFast_sound m5i_pe_chk_320 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_321 (by omega) (by omega)) else (if h : i < 20084 then checkRangeFast_sound m5i_pe_chk_322 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_323 (by omega) (by omega))) else (if h : i < 20217 then (if h : i < 20166 then checkRangeFast_sound m5i_pe_chk_324 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_325 (by omega) (by omega)) else (if h : i < 20258 then checkRangeFast_sound m5i_pe_chk_326 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_327 (by omega) (by omega))))
          else
            if h : i < 21110 then
              if h : i < 20656 then
                (if h : i < 20450 then (if h : i < 20358 then checkRangeFast_sound m5i_pe_chk_328 (by omega) (by omega) else (if h : i < 20404 then checkRangeFast_sound m5i_pe_chk_329 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_330 (by omega) (by omega))) else (if h : i < 20553 then (if h : i < 20493 then checkRangeFast_sound m5i_pe_chk_331 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_332 (by omega) (by omega)) else (if h : i < 20594 then checkRangeFast_sound m5i_pe_chk_333 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_334 (by omega) (by omega))))
              else
                (if h : i < 20857 then (if h : i < 20768 then (if h : i < 20715 then checkRangeFast_sound m5i_pe_chk_335 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_336 (by omega) (by omega)) else (if h : i < 20808 then checkRangeFast_sound m5i_pe_chk_337 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_338 (by omega) (by omega))) else (if h : i < 20990 then (if h : i < 20909 then checkRangeFast_sound m5i_pe_chk_339 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_340 (by omega) (by omega)) else (if h : i < 21058 then checkRangeFast_sound m5i_pe_chk_341 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_342 (by omega) (by omega))))
            else
              if h : i < 21743 then
                (if h : i < 21329 then (if h : i < 21162 then checkRangeFast_sound m5i_pe_chk_343 (by omega) (by omega) else (if h : i < 21266 then checkRangeFast_sound m5i_pe_chk_344 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_345 (by omega) (by omega))) else (if h : i < 21491 then (if h : i < 21389 then checkRangeFast_sound m5i_pe_chk_346 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_347 (by omega) (by omega)) else (if h : i < 21630 then checkRangeFast_sound m5i_pe_chk_348 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_349 (by omega) (by omega))))
              else
                (if h : i < 21904 then (if h : i < 21836 then (if h : i < 21794 then checkRangeFast_sound m5i_pe_chk_350 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_351 (by omega) (by omega)) else (if h : i < 21868 then checkRangeFast_sound m5i_pe_chk_352 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_353 (by omega) (by omega))) else (if h : i < 21962 then (if h : i < 21934 then checkRangeFast_sound m5i_pe_chk_354 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_355 (by omega) (by omega)) else (if h : i < 22103 then checkRangeFast_sound m5i_pe_chk_356 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_357 (by omega) (by omega))))
      else
        if h : i < 27959 then
          if h : i < 25722 then
            if h : i < 24052 then
              if h : i < 23316 then
                (if h : i < 22756 then (if h : i < 22384 then checkRangeFast_sound m5i_pe_chk_358 (by omega) (by omega) else (if h : i < 22581 then checkRangeFast_sound m5i_pe_chk_359 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_360 (by omega) (by omega))) else (if h : i < 23073 then (if h : i < 22924 then checkRangeFast_sound m5i_pe_chk_361 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_362 (by omega) (by omega)) else (if h : i < 23190 then checkRangeFast_sound m5i_pe_chk_363 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_364 (by omega) (by omega))))
              else
                (if h : i < 23690 then (if h : i < 23507 then (if h : i < 23407 then checkRangeFast_sound m5i_pe_chk_365 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_366 (by omega) (by omega)) else (if h : i < 23611 then checkRangeFast_sound m5i_pe_chk_367 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_368 (by omega) (by omega))) else (if h : i < 23875 then (if h : i < 23787 then checkRangeFast_sound m5i_pe_chk_369 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_370 (by omega) (by omega)) else (if h : i < 23959 then checkRangeFast_sound m5i_pe_chk_371 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_372 (by omega) (by omega))))
            else
              if h : i < 24703 then
                (if h : i < 24319 then (if h : i < 24135 then checkRangeFast_sound m5i_pe_chk_373 (by omega) (by omega) else (if h : i < 24225 then checkRangeFast_sound m5i_pe_chk_374 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_375 (by omega) (by omega))) else (if h : i < 24499 then (if h : i < 24397 then checkRangeFast_sound m5i_pe_chk_376 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_377 (by omega) (by omega)) else (if h : i < 24603 then checkRangeFast_sound m5i_pe_chk_378 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_379 (by omega) (by omega))))
              else
                (if h : i < 25139 then (if h : i < 24921 then (if h : i < 24799 then checkRangeFast_sound m5i_pe_chk_380 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_381 (by omega) (by omega)) else (if h : i < 25028 then checkRangeFast_sound m5i_pe_chk_382 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_383 (by omega) (by omega))) else (if h : i < 25369 then (if h : i < 25243 then checkRangeFast_sound m5i_pe_chk_384 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_385 (by omega) (by omega)) else (if h : i < 25613 then checkRangeFast_sound m5i_pe_chk_386 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_387 (by omega) (by omega))))
          else
            if h : i < 27118 then
              if h : i < 26377 then
                (if h : i < 25977 then (if h : i < 25818 then checkRangeFast_sound m5i_pe_chk_388 (by omega) (by omega) else (if h : i < 25877 then checkRangeFast_sound m5i_pe_chk_389 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_390 (by omega) (by omega))) else (if h : i < 26179 then (if h : i < 26055 then checkRangeFast_sound m5i_pe_chk_391 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_392 (by omega) (by omega)) else (if h : i < 26261 then checkRangeFast_sound m5i_pe_chk_393 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_394 (by omega) (by omega))))
              else
                (if h : i < 26791 then (if h : i < 26621 then (if h : i < 26494 then checkRangeFast_sound m5i_pe_chk_395 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_396 (by omega) (by omega)) else (if h : i < 26709 then checkRangeFast_sound m5i_pe_chk_397 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_398 (by omega) (by omega))) else (if h : i < 26968 then (if h : i < 26893 then checkRangeFast_sound m5i_pe_chk_399 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_400 (by omega) (by omega)) else (if h : i < 27034 then checkRangeFast_sound m5i_pe_chk_401 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_402 (by omega) (by omega))))
            else
              if h : i < 27530 then
                (if h : i < 27305 then (if h : i < 27183 then checkRangeFast_sound m5i_pe_chk_403 (by omega) (by omega) else (if h : i < 27238 then checkRangeFast_sound m5i_pe_chk_404 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_405 (by omega) (by omega))) else (if h : i < 27425 then (if h : i < 27371 then checkRangeFast_sound m5i_pe_chk_406 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_407 (by omega) (by omega)) else (if h : i < 27476 then checkRangeFast_sound m5i_pe_chk_408 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_409 (by omega) (by omega))))
              else
                (if h : i < 27742 then (if h : i < 27650 then (if h : i < 27596 then checkRangeFast_sound m5i_pe_chk_410 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_411 (by omega) (by omega)) else (if h : i < 27697 then checkRangeFast_sound m5i_pe_chk_412 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_413 (by omega) (by omega))) else (if h : i < 27863 then (if h : i < 27802 then checkRangeFast_sound m5i_pe_chk_414 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_415 (by omega) (by omega)) else (if h : i < 27907 then checkRangeFast_sound m5i_pe_chk_416 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_417 (by omega) (by omega))))
        else
          if h : i < 29870 then
            if h : i < 28784 then
              if h : i < 28334 then
                (if h : i < 28116 then (if h : i < 28009 then checkRangeFast_sound m5i_pe_chk_418 (by omega) (by omega) else (if h : i < 28064 then checkRangeFast_sound m5i_pe_chk_419 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_420 (by omega) (by omega))) else (if h : i < 28219 then (if h : i < 28164 then checkRangeFast_sound m5i_pe_chk_421 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_422 (by omega) (by omega)) else (if h : i < 28273 then checkRangeFast_sound m5i_pe_chk_423 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_424 (by omega) (by omega))))
              else
                (if h : i < 28538 then (if h : i < 28430 then (if h : i < 28379 then checkRangeFast_sound m5i_pe_chk_425 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_426 (by omega) (by omega)) else (if h : i < 28477 then checkRangeFast_sound m5i_pe_chk_427 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_428 (by omega) (by omega))) else (if h : i < 28642 then (if h : i < 28591 then checkRangeFast_sound m5i_pe_chk_429 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_430 (by omega) (by omega)) else (if h : i < 28714 then checkRangeFast_sound m5i_pe_chk_431 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_432 (by omega) (by omega))))
            else
              if h : i < 29252 then
                (if h : i < 28996 then (if h : i < 28840 then checkRangeFast_sound m5i_pe_chk_433 (by omega) (by omega) else (if h : i < 28914 then checkRangeFast_sound m5i_pe_chk_434 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_435 (by omega) (by omega))) else (if h : i < 29120 then (if h : i < 29056 then checkRangeFast_sound m5i_pe_chk_436 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_437 (by omega) (by omega)) else (if h : i < 29196 then checkRangeFast_sound m5i_pe_chk_438 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_439 (by omega) (by omega))))
              else
                (if h : i < 29632 then (if h : i < 29394 then (if h : i < 29326 then checkRangeFast_sound m5i_pe_chk_440 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_441 (by omega) (by omega)) else (if h : i < 29485 then checkRangeFast_sound m5i_pe_chk_442 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_443 (by omega) (by omega))) else (if h : i < 29812 then (if h : i < 29761 then checkRangeFast_sound m5i_pe_chk_444 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_445 (by omega) (by omega)) else (if h : i < 29845 then checkRangeFast_sound m5i_pe_chk_446 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_447 (by omega) (by omega))))
          else
            if h : i < 31656 then
              if h : i < 30711 then
                (if h : i < 30144 then (if h : i < 29897 then checkRangeFast_sound m5i_pe_chk_448 (by omega) (by omega) else (if h : i < 30020 then checkRangeFast_sound m5i_pe_chk_449 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_450 (by omega) (by omega))) else (if h : i < 30395 then (if h : i < 30276 then checkRangeFast_sound m5i_pe_chk_451 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_452 (by omega) (by omega)) else (if h : i < 30563 then checkRangeFast_sound m5i_pe_chk_453 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_454 (by omega) (by omega))))
              else
                (if h : i < 31219 then (if h : i < 30989 then (if h : i < 30877 then checkRangeFast_sound m5i_pe_chk_455 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_456 (by omega) (by omega)) else (if h : i < 31104 then checkRangeFast_sound m5i_pe_chk_457 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_458 (by omega) (by omega))) else (if h : i < 31436 then (if h : i < 31328 then checkRangeFast_sound m5i_pe_chk_459 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_460 (by omega) (by omega)) else (if h : i < 31534 then checkRangeFast_sound m5i_pe_chk_461 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_462 (by omega) (by omega))))
            else
              if h : i < 32328 then
                (if h : i < 31971 then (if h : i < 31737 then checkRangeFast_sound m5i_pe_chk_463 (by omega) (by omega) else (if h : i < 31852 then checkRangeFast_sound m5i_pe_chk_464 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_465 (by omega) (by omega))) else (if h : i < 32208 then (if h : i < 32147 then checkRangeFast_sound m5i_pe_chk_466 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_467 (by omega) (by omega)) else (if h : i < 32248 then checkRangeFast_sound m5i_pe_chk_468 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_469 (by omega) (by omega))))
              else
                (if h : i < 32643 then (if h : i < 32478 then (if h : i < 32371 then checkRangeFast_sound m5i_pe_chk_470 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_471 (by omega) (by omega)) else (if h : i < 32566 then checkRangeFast_sound m5i_pe_chk_472 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_473 (by omega) (by omega))) else (if h : i < 32850 then (if h : i < 32754 then checkRangeFast_sound m5i_pe_chk_474 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_475 (by omega) (by omega)) else (if h : i < 32933 then checkRangeFast_sound m5i_pe_chk_476 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_477 (by omega) (by omega))))
  else
    if h : i < 52624 then
      if h : i < 44364 then
        if h : i < 38602 then
          if h : i < 35591 then
            if h : i < 34342 then
              if h : i < 33768 then
                (if h : i < 33405 then (if h : i < 33191 then checkRangeFast_sound m5i_pe_chk_478 (by omega) (by omega) else (if h : i < 33299 then checkRangeFast_sound m5i_pe_chk_479 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_480 (by omega) (by omega))) else (if h : i < 33592 then (if h : i < 33503 then checkRangeFast_sound m5i_pe_chk_481 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_482 (by omega) (by omega)) else (if h : i < 33683 then checkRangeFast_sound m5i_pe_chk_483 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_484 (by omega) (by omega))))
              else
                (if h : i < 34032 then (if h : i < 33851 then checkRangeFast_sound m5i_pe_chk_485 (by omega) (by omega) else (if h : i < 33963 then checkRangeFast_sound m5i_pe_chk_486 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_487 (by omega) (by omega))) else (if h : i < 34184 then (if h : i < 34112 then checkRangeFast_sound m5i_pe_chk_488 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_489 (by omega) (by omega)) else (if h : i < 34276 then checkRangeFast_sound m5i_pe_chk_490 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_491 (by omega) (by omega))))
            else
              if h : i < 34869 then
                (if h : i < 34554 then (if h : i < 34415 then checkRangeFast_sound m5i_pe_chk_492 (by omega) (by omega) else (if h : i < 34491 then checkRangeFast_sound m5i_pe_chk_493 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_494 (by omega) (by omega))) else (if h : i < 34720 then (if h : i < 34634 then checkRangeFast_sound m5i_pe_chk_495 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_496 (by omega) (by omega)) else (if h : i < 34808 then checkRangeFast_sound m5i_pe_chk_497 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_498 (by omega) (by omega))))
              else
                (if h : i < 35306 then (if h : i < 35075 then (if h : i < 35007 then checkRangeFast_sound m5i_pe_chk_499 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_500 (by omega) (by omega)) else (if h : i < 35185 then checkRangeFast_sound m5i_pe_chk_501 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_502 (by omega) (by omega))) else (if h : i < 35515 then (if h : i < 35461 then checkRangeFast_sound m5i_pe_chk_503 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_504 (by omega) (by omega)) else (if h : i < 35556 then checkRangeFast_sound m5i_pe_chk_505 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_506 (by omega) (by omega))))
          else
            if h : i < 37115 then
              if h : i < 36093 then
                (if h : i < 35678 then (if h : i < 35623 then checkRangeFast_sound m5i_pe_chk_507 (by omega) (by omega) else (if h : i < 35653 then checkRangeFast_sound m5i_pe_chk_508 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_509 (by omega) (by omega))) else (if h : i < 35878 then (if h : i < 35757 then checkRangeFast_sound m5i_pe_chk_510 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_511 (by omega) (by omega)) else (if h : i < 35984 then checkRangeFast_sound m5i_pe_chk_512 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_513 (by omega) (by omega))))
              else
                (if h : i < 36642 then (if h : i < 36404 then (if h : i < 36263 then checkRangeFast_sound m5i_pe_chk_514 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_515 (by omega) (by omega)) else (if h : i < 36524 then checkRangeFast_sound m5i_pe_chk_516 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_517 (by omega) (by omega))) else (if h : i < 36858 then (if h : i < 36753 then checkRangeFast_sound m5i_pe_chk_518 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_519 (by omega) (by omega)) else (if h : i < 36973 then checkRangeFast_sound m5i_pe_chk_520 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_521 (by omega) (by omega))))
            else
              if h : i < 37530 then
                (if h : i < 37235 then (if h : i < 37171 then checkRangeFast_sound m5i_pe_chk_522 (by omega) (by omega) else (if h : i < 37204 then checkRangeFast_sound m5i_pe_chk_523 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_524 (by omega) (by omega))) else (if h : i < 37334 then (if h : i < 37256 then checkRangeFast_sound m5i_pe_chk_525 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_526 (by omega) (by omega)) else (if h : i < 37442 then checkRangeFast_sound m5i_pe_chk_527 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_528 (by omega) (by omega))))
              else
                (if h : i < 38104 then (if h : i < 37798 then (if h : i < 37683 then checkRangeFast_sound m5i_pe_chk_529 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_530 (by omega) (by omega)) else (if h : i < 37962 then checkRangeFast_sound m5i_pe_chk_531 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_532 (by omega) (by omega))) else (if h : i < 38366 then (if h : i < 38235 then checkRangeFast_sound m5i_pe_chk_533 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_534 (by omega) (by omega)) else (if h : i < 38494 then checkRangeFast_sound m5i_pe_chk_535 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_536 (by omega) (by omega))))
        else
          if h : i < 41523 then
            if h : i < 40014 then
              if h : i < 39386 then
                (if h : i < 38918 then (if h : i < 38709 then checkRangeFast_sound m5i_pe_chk_537 (by omega) (by omega) else (if h : i < 38812 then checkRangeFast_sound m5i_pe_chk_538 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_539 (by omega) (by omega))) else (if h : i < 39215 then (if h : i < 39055 then checkRangeFast_sound m5i_pe_chk_540 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_541 (by omega) (by omega)) else (if h : i < 39343 then checkRangeFast_sound m5i_pe_chk_542 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_543 (by omega) (by omega))))
              else
                (if h : i < 39659 then (if h : i < 39442 then (if h : i < 39414 then checkRangeFast_sound m5i_pe_chk_544 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_545 (by omega) (by omega)) else (if h : i < 39530 then checkRangeFast_sound m5i_pe_chk_546 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_547 (by omega) (by omega))) else (if h : i < 39896 then (if h : i < 39774 then checkRangeFast_sound m5i_pe_chk_548 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_549 (by omega) (by omega)) else (if h : i < 39948 then checkRangeFast_sound m5i_pe_chk_550 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_551 (by omega) (by omega))))
            else
              if h : i < 40668 then
                (if h : i < 40379 then (if h : i < 40167 then checkRangeFast_sound m5i_pe_chk_552 (by omega) (by omega) else (if h : i < 40320 then checkRangeFast_sound m5i_pe_chk_553 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_554 (by omega) (by omega))) else (if h : i < 40453 then (if h : i < 40423 then checkRangeFast_sound m5i_pe_chk_555 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_556 (by omega) (by omega)) else (if h : i < 40586 then checkRangeFast_sound m5i_pe_chk_557 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_558 (by omega) (by omega))))
              else
                (if h : i < 41019 then (if h : i < 40789 then (if h : i < 40708 then checkRangeFast_sound m5i_pe_chk_559 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_560 (by omega) (by omega)) else (if h : i < 40898 then checkRangeFast_sound m5i_pe_chk_561 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_562 (by omega) (by omega))) else (if h : i < 41293 then (if h : i < 41141 then checkRangeFast_sound m5i_pe_chk_563 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_564 (by omega) (by omega)) else (if h : i < 41419 then checkRangeFast_sound m5i_pe_chk_565 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_566 (by omega) (by omega))))
          else
            if h : i < 42998 then
              if h : i < 42057 then
                (if h : i < 41805 then (if h : i < 41638 then checkRangeFast_sound m5i_pe_chk_567 (by omega) (by omega) else (if h : i < 41757 then checkRangeFast_sound m5i_pe_chk_568 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_569 (by omega) (by omega))) else (if h : i < 41862 then (if h : i < 41833 then checkRangeFast_sound m5i_pe_chk_570 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_571 (by omega) (by omega)) else (if h : i < 41937 then checkRangeFast_sound m5i_pe_chk_572 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_573 (by omega) (by omega))))
              else
                (if h : i < 42556 then (if h : i < 42268 then (if h : i < 42156 then checkRangeFast_sound m5i_pe_chk_574 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_575 (by omega) (by omega)) else (if h : i < 42408 then checkRangeFast_sound m5i_pe_chk_576 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_577 (by omega) (by omega))) else (if h : i < 42781 then (if h : i < 42674 then checkRangeFast_sound m5i_pe_chk_578 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_579 (by omega) (by omega)) else (if h : i < 42882 then checkRangeFast_sound m5i_pe_chk_580 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_581 (by omega) (by omega))))
            else
              if h : i < 43672 then
                (if h : i < 43282 then (if h : i < 43085 then checkRangeFast_sound m5i_pe_chk_582 (by omega) (by omega) else (if h : i < 43195 then checkRangeFast_sound m5i_pe_chk_583 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_584 (by omega) (by omega))) else (if h : i < 43562 then (if h : i < 43501 then checkRangeFast_sound m5i_pe_chk_585 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_586 (by omega) (by omega)) else (if h : i < 43608 then checkRangeFast_sound m5i_pe_chk_587 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_588 (by omega) (by omega))))
              else
                (if h : i < 43970 then (if h : i < 43814 then (if h : i < 43741 then checkRangeFast_sound m5i_pe_chk_589 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_590 (by omega) (by omega)) else (if h : i < 43898 then checkRangeFast_sound m5i_pe_chk_591 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_592 (by omega) (by omega))) else (if h : i < 44176 then (if h : i < 44077 then checkRangeFast_sound m5i_pe_chk_593 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_594 (by omega) (by omega)) else (if h : i < 44266 then checkRangeFast_sound m5i_pe_chk_595 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_596 (by omega) (by omega))))
      else
        if h : i < 48460 then
          if h : i < 46480 then
            if h : i < 45277 then
              if h : i < 44844 then
                (if h : i < 44594 then (if h : i < 44431 then checkRangeFast_sound m5i_pe_chk_597 (by omega) (by omega) else (if h : i < 44516 then checkRangeFast_sound m5i_pe_chk_598 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_599 (by omega) (by omega))) else (if h : i < 44785 then (if h : i < 44696 then checkRangeFast_sound m5i_pe_chk_600 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_601 (by omega) (by omega)) else (if h : i < 44821 then checkRangeFast_sound m5i_pe_chk_602 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_603 (by omega) (by omega))))
              else
                (if h : i < 44960 then (if h : i < 44885 then (if h : i < 44865 then checkRangeFast_sound m5i_pe_chk_604 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_605 (by omega) (by omega)) else (if h : i < 44901 then checkRangeFast_sound m5i_pe_chk_606 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_607 (by omega) (by omega))) else (if h : i < 45099 then (if h : i < 45028 then checkRangeFast_sound m5i_pe_chk_608 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_609 (by omega) (by omega)) else (if h : i < 45188 then checkRangeFast_sound m5i_pe_chk_610 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_611 (by omega) (by omega))))
            else
              if h : i < 45926 then
                (if h : i < 45573 then (if h : i < 45351 then checkRangeFast_sound m5i_pe_chk_612 (by omega) (by omega) else (if h : i < 45463 then checkRangeFast_sound m5i_pe_chk_613 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_614 (by omega) (by omega))) else (if h : i < 45773 then (if h : i < 45670 then checkRangeFast_sound m5i_pe_chk_615 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_616 (by omega) (by omega)) else (if h : i < 45844 then checkRangeFast_sound m5i_pe_chk_617 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_618 (by omega) (by omega))))
              else
                (if h : i < 46185 then (if h : i < 46067 then (if h : i < 45981 then checkRangeFast_sound m5i_pe_chk_619 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_620 (by omega) (by omega)) else (if h : i < 46114 then checkRangeFast_sound m5i_pe_chk_621 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_622 (by omega) (by omega))) else (if h : i < 46385 then (if h : i < 46253 then checkRangeFast_sound m5i_pe_chk_623 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_624 (by omega) (by omega)) else (if h : i < 46444 then checkRangeFast_sound m5i_pe_chk_625 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_626 (by omega) (by omega))))
          else
            if h : i < 47450 then
              if h : i < 46757 then
                (if h : i < 46545 then (if h : i < 46506 then checkRangeFast_sound m5i_pe_chk_627 (by omega) (by omega) else (if h : i < 46527 then checkRangeFast_sound m5i_pe_chk_628 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_629 (by omega) (by omega))) else (if h : i < 46581 then (if h : i < 46563 then checkRangeFast_sound m5i_pe_chk_630 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_631 (by omega) (by omega)) else (if h : i < 46644 then checkRangeFast_sound m5i_pe_chk_632 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_633 (by omega) (by omega))))
              else
                (if h : i < 47241 then (if h : i < 47055 then (if h : i < 46935 then checkRangeFast_sound m5i_pe_chk_634 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_635 (by omega) (by omega)) else (if h : i < 47176 then checkRangeFast_sound m5i_pe_chk_636 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_637 (by omega) (by omega))) else (if h : i < 47343 then (if h : i < 47283 then checkRangeFast_sound m5i_pe_chk_638 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_639 (by omega) (by omega)) else (if h : i < 47374 then checkRangeFast_sound m5i_pe_chk_640 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_641 (by omega) (by omega))))
            else
              if h : i < 47939 then
                (if h : i < 47647 then (if h : i < 47512 then checkRangeFast_sound m5i_pe_chk_642 (by omega) (by omega) else (if h : i < 47572 then checkRangeFast_sound m5i_pe_chk_643 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_644 (by omega) (by omega))) else (if h : i < 47778 then (if h : i < 47705 then checkRangeFast_sound m5i_pe_chk_645 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_646 (by omega) (by omega)) else (if h : i < 47865 then checkRangeFast_sound m5i_pe_chk_647 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_648 (by omega) (by omega))))
              else
                (if h : i < 48214 then (if h : i < 48097 then (if h : i < 48010 then checkRangeFast_sound m5i_pe_chk_649 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_650 (by omega) (by omega)) else (if h : i < 48154 then checkRangeFast_sound m5i_pe_chk_651 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_652 (by omega) (by omega))) else (if h : i < 48341 then (if h : i < 48287 then checkRangeFast_sound m5i_pe_chk_653 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_654 (by omega) (by omega)) else (if h : i < 48412 then checkRangeFast_sound m5i_pe_chk_655 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_656 (by omega) (by omega))))
        else
          if h : i < 50558 then
            if h : i < 49156 then
              if h : i < 48806 then
                (if h : i < 48712 then (if h : i < 48535 then checkRangeFast_sound m5i_pe_chk_657 (by omega) (by omega) else (if h : i < 48600 then checkRangeFast_sound m5i_pe_chk_658 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_659 (by omega) (by omega))) else (if h : i < 48770 then (if h : i < 48748 then checkRangeFast_sound m5i_pe_chk_660 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_661 (by omega) (by omega)) else (if h : i < 48789 then checkRangeFast_sound m5i_pe_chk_662 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_663 (by omega) (by omega))))
              else
                (if h : i < 48900 then (if h : i < 48840 then (if h : i < 48822 then checkRangeFast_sound m5i_pe_chk_664 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_665 (by omega) (by omega)) else (if h : i < 48857 then checkRangeFast_sound m5i_pe_chk_666 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_667 (by omega) (by omega))) else (if h : i < 49025 then (if h : i < 48941 then checkRangeFast_sound m5i_pe_chk_668 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_669 (by omega) (by omega)) else (if h : i < 49098 then checkRangeFast_sound m5i_pe_chk_670 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_671 (by omega) (by omega))))
            else
              if h : i < 49847 then
                (if h : i < 49444 then (if h : i < 49264 then checkRangeFast_sound m5i_pe_chk_672 (by omega) (by omega) else (if h : i < 49331 then checkRangeFast_sound m5i_pe_chk_673 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_674 (by omega) (by omega))) else (if h : i < 49656 then (if h : i < 49541 then checkRangeFast_sound m5i_pe_chk_675 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_676 (by omega) (by omega)) else (if h : i < 49739 then checkRangeFast_sound m5i_pe_chk_677 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_678 (by omega) (by omega))))
              else
                (if h : i < 50170 then (if h : i < 50019 then (if h : i < 49926 then checkRangeFast_sound m5i_pe_chk_679 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_680 (by omega) (by omega)) else (if h : i < 50088 then checkRangeFast_sound m5i_pe_chk_681 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_682 (by omega) (by omega))) else (if h : i < 50328 then (if h : i < 50245 then checkRangeFast_sound m5i_pe_chk_683 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_684 (by omega) (by omega)) else (if h : i < 50450 then checkRangeFast_sound m5i_pe_chk_685 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_686 (by omega) (by omega))))
          else
            if h : i < 51561 then
              if h : i < 50814 then
                (if h : i < 50661 then (if h : i < 50608 then checkRangeFast_sound m5i_pe_chk_687 (by omega) (by omega) else (if h : i < 50632 then checkRangeFast_sound m5i_pe_chk_688 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_689 (by omega) (by omega))) else (if h : i < 50702 then (if h : i < 50683 then checkRangeFast_sound m5i_pe_chk_690 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_691 (by omega) (by omega)) else (if h : i < 50759 then checkRangeFast_sound m5i_pe_chk_692 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_693 (by omega) (by omega))))
              else
                (if h : i < 51131 then (if h : i < 50956 then (if h : i < 50881 then checkRangeFast_sound m5i_pe_chk_694 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_695 (by omega) (by omega)) else (if h : i < 51055 then checkRangeFast_sound m5i_pe_chk_696 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_697 (by omega) (by omega))) else (if h : i < 51349 then (if h : i < 51209 then checkRangeFast_sound m5i_pe_chk_698 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_699 (by omega) (by omega)) else (if h : i < 51462 then checkRangeFast_sound m5i_pe_chk_700 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_701 (by omega) (by omega))))
            else
              if h : i < 52188 then
                (if h : i < 51844 then (if h : i < 51664 then checkRangeFast_sound m5i_pe_chk_702 (by omega) (by omega) else (if h : i < 51753 then checkRangeFast_sound m5i_pe_chk_703 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_704 (by omega) (by omega))) else (if h : i < 52020 then (if h : i < 51939 then checkRangeFast_sound m5i_pe_chk_705 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_706 (by omega) (by omega)) else (if h : i < 52117 then checkRangeFast_sound m5i_pe_chk_707 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_708 (by omega) (by omega))))
              else
                (if h : i < 52545 then (if h : i < 52435 then (if h : i < 52287 then checkRangeFast_sound m5i_pe_chk_709 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_710 (by omega) (by omega)) else (if h : i < 52519 then checkRangeFast_sound m5i_pe_chk_711 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_712 (by omega) (by omega))) else (if h : i < 52589 then (if h : i < 52570 then checkRangeFast_sound m5i_pe_chk_713 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_714 (by omega) (by omega)) else (if h : i < 52608 then checkRangeFast_sound m5i_pe_chk_715 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_716 (by omega) (by omega))))
    else
      if h : i < 62365 then
        if h : i < 57747 then
          if h : i < 55044 then
            if h : i < 54181 then
              if h : i < 53330 then
                (if h : i < 52828 then (if h : i < 52663 then checkRangeFast_sound m5i_pe_chk_717 (by omega) (by omega) else (if h : i < 52721 then checkRangeFast_sound m5i_pe_chk_718 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_719 (by omega) (by omega))) else (if h : i < 53044 then (if h : i < 52938 then checkRangeFast_sound m5i_pe_chk_720 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_721 (by omega) (by omega)) else (if h : i < 53180 then checkRangeFast_sound m5i_pe_chk_722 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_723 (by omega) (by omega))))
              else
                (if h : i < 53717 then (if h : i < 53449 then checkRangeFast_sound m5i_pe_chk_724 (by omega) (by omega) else (if h : i < 53575 then checkRangeFast_sound m5i_pe_chk_725 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_726 (by omega) (by omega))) else (if h : i < 53918 then (if h : i < 53827 then checkRangeFast_sound m5i_pe_chk_727 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_728 (by omega) (by omega)) else (if h : i < 54043 then checkRangeFast_sound m5i_pe_chk_729 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_730 (by omega) (by omega))))
            else
              if h : i < 54546 then
                (if h : i < 54362 then (if h : i < 54305 then checkRangeFast_sound m5i_pe_chk_731 (by omega) (by omega) else (if h : i < 54335 then checkRangeFast_sound m5i_pe_chk_732 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_733 (by omega) (by omega))) else (if h : i < 54419 then (if h : i < 54395 then checkRangeFast_sound m5i_pe_chk_734 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_735 (by omega) (by omega)) else (if h : i < 54490 then checkRangeFast_sound m5i_pe_chk_736 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_737 (by omega) (by omega))))
              else
                (if h : i < 54642 then (if h : i < 54602 then (if h : i < 54578 then checkRangeFast_sound m5i_pe_chk_738 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_739 (by omega) (by omega)) else (if h : i < 54624 then checkRangeFast_sound m5i_pe_chk_740 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_741 (by omega) (by omega))) else (if h : i < 54795 then (if h : i < 54696 then checkRangeFast_sound m5i_pe_chk_742 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_743 (by omega) (by omega)) else (if h : i < 54913 then checkRangeFast_sound m5i_pe_chk_744 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_745 (by omega) (by omega))))
          else
            if h : i < 56752 then
              if h : i < 55940 then
                (if h : i < 55464 then (if h : i < 55206 then checkRangeFast_sound m5i_pe_chk_746 (by omega) (by omega) else (if h : i < 55335 then checkRangeFast_sound m5i_pe_chk_747 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_748 (by omega) (by omega))) else (if h : i < 55668 then (if h : i < 55560 then checkRangeFast_sound m5i_pe_chk_749 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_750 (by omega) (by omega)) else (if h : i < 55782 then checkRangeFast_sound m5i_pe_chk_751 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_752 (by omega) (by omega))))
              else
                (if h : i < 56317 then (if h : i < 56133 then (if h : i < 56053 then checkRangeFast_sound m5i_pe_chk_753 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_754 (by omega) (by omega)) else (if h : i < 56233 then checkRangeFast_sound m5i_pe_chk_755 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_756 (by omega) (by omega))) else (if h : i < 56555 then (if h : i < 56438 then checkRangeFast_sound m5i_pe_chk_757 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_758 (by omega) (by omega)) else (if h : i < 56659 then checkRangeFast_sound m5i_pe_chk_759 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_760 (by omega) (by omega))))
            else
              if h : i < 57151 then
                (if h : i < 57021 then (if h : i < 56840 then checkRangeFast_sound m5i_pe_chk_761 (by omega) (by omega) else (if h : i < 56919 then checkRangeFast_sound m5i_pe_chk_762 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_763 (by omega) (by omega))) else (if h : i < 57097 then (if h : i < 57070 then checkRangeFast_sound m5i_pe_chk_764 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_765 (by omega) (by omega)) else (if h : i < 57125 then checkRangeFast_sound m5i_pe_chk_766 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_767 (by omega) (by omega))))
              else
                (if h : i < 57447 then (if h : i < 57277 then (if h : i < 57207 then checkRangeFast_sound m5i_pe_chk_768 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_769 (by omega) (by omega)) else (if h : i < 57355 then checkRangeFast_sound m5i_pe_chk_770 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_771 (by omega) (by omega))) else (if h : i < 57604 then (if h : i < 57531 then checkRangeFast_sound m5i_pe_chk_772 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_773 (by omega) (by omega)) else (if h : i < 57664 then checkRangeFast_sound m5i_pe_chk_774 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_775 (by omega) (by omega))))
        else
          if h : i < 59975 then
            if h : i < 59076 then
              if h : i < 58180 then
                (if h : i < 57855 then (if h : i < 57790 then checkRangeFast_sound m5i_pe_chk_776 (by omega) (by omega) else (if h : i < 57825 then checkRangeFast_sound m5i_pe_chk_777 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_778 (by omega) (by omega))) else (if h : i < 57990 then (if h : i < 57912 then checkRangeFast_sound m5i_pe_chk_779 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_780 (by omega) (by omega)) else (if h : i < 58072 then checkRangeFast_sound m5i_pe_chk_781 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_782 (by omega) (by omega))))
              else
                (if h : i < 58662 then (if h : i < 58408 then (if h : i < 58271 then checkRangeFast_sound m5i_pe_chk_783 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_784 (by omega) (by omega)) else (if h : i < 58534 then checkRangeFast_sound m5i_pe_chk_785 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_786 (by omega) (by omega))) else (if h : i < 58877 then (if h : i < 58789 then checkRangeFast_sound m5i_pe_chk_787 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_788 (by omega) (by omega)) else (if h : i < 58972 then checkRangeFast_sound m5i_pe_chk_789 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_790 (by omega) (by omega))))
            else
              if h : i < 59469 then
                (if h : i < 59334 then (if h : i < 59175 then checkRangeFast_sound m5i_pe_chk_791 (by omega) (by omega) else (if h : i < 59285 then checkRangeFast_sound m5i_pe_chk_792 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_793 (by omega) (by omega))) else (if h : i < 59393 then (if h : i < 59368 then checkRangeFast_sound m5i_pe_chk_794 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_795 (by omega) (by omega)) else (if h : i < 59420 then checkRangeFast_sound m5i_pe_chk_796 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_797 (by omega) (by omega))))
              else
                (if h : i < 59765 then (if h : i < 59594 then (if h : i < 59521 then checkRangeFast_sound m5i_pe_chk_798 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_799 (by omega) (by omega)) else (if h : i < 59675 then checkRangeFast_sound m5i_pe_chk_800 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_801 (by omega) (by omega))) else (if h : i < 59884 then (if h : i < 59834 then checkRangeFast_sound m5i_pe_chk_802 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_803 (by omega) (by omega)) else (if h : i < 59942 then checkRangeFast_sound m5i_pe_chk_804 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_805 (by omega) (by omega))))
          else
            if h : i < 61303 then
              if h : i < 60449 then
                (if h : i < 60032 then (if h : i < 59996 then checkRangeFast_sound m5i_pe_chk_806 (by omega) (by omega) else (if h : i < 60015 then checkRangeFast_sound m5i_pe_chk_807 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_808 (by omega) (by omega))) else (if h : i < 60095 then (if h : i < 60048 then checkRangeFast_sound m5i_pe_chk_809 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_810 (by omega) (by omega)) else (if h : i < 60318 then checkRangeFast_sound m5i_pe_chk_811 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_812 (by omega) (by omega))))
              else
                (if h : i < 60873 then (if h : i < 60691 then (if h : i < 60510 then checkRangeFast_sound m5i_pe_chk_813 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_814 (by omega) (by omega)) else (if h : i < 60825 then checkRangeFast_sound m5i_pe_chk_815 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_816 (by omega) (by omega))) else (if h : i < 61040 then (if h : i < 60981 then checkRangeFast_sound m5i_pe_chk_817 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_818 (by omega) (by omega)) else (if h : i < 61213 then checkRangeFast_sound m5i_pe_chk_819 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_820 (by omega) (by omega))))
            else
              if h : i < 61832 then
                (if h : i < 61576 then (if h : i < 61411 then checkRangeFast_sound m5i_pe_chk_821 (by omega) (by omega) else (if h : i < 61462 then checkRangeFast_sound m5i_pe_chk_822 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_823 (by omega) (by omega))) else (if h : i < 61748 then (if h : i < 61666 then checkRangeFast_sound m5i_pe_chk_824 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_825 (by omega) (by omega)) else (if h : i < 61800 then checkRangeFast_sound m5i_pe_chk_826 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_827 (by omega) (by omega))))
              else
                (if h : i < 62037 then (if h : i < 61958 then (if h : i < 61854 then checkRangeFast_sound m5i_pe_chk_828 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_829 (by omega) (by omega)) else (if h : i < 62012 then checkRangeFast_sound m5i_pe_chk_830 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_831 (by omega) (by omega))) else (if h : i < 62281 then (if h : i < 62197 then checkRangeFast_sound m5i_pe_chk_832 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_833 (by omega) (by omega)) else (if h : i < 62330 then checkRangeFast_sound m5i_pe_chk_834 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_835 (by omega) (by omega))))
      else
        if h : i < 67082 then
          if h : i < 64783 then
            if h : i < 63625 then
              if h : i < 63139 then
                (if h : i < 62798 then (if h : i < 62522 then checkRangeFast_sound m5i_pe_chk_836 (by omega) (by omega) else (if h : i < 62694 then checkRangeFast_sound m5i_pe_chk_837 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_838 (by omega) (by omega))) else (if h : i < 62935 then (if h : i < 62892 then checkRangeFast_sound m5i_pe_chk_839 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_840 (by omega) (by omega)) else (if h : i < 63085 then checkRangeFast_sound m5i_pe_chk_841 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_842 (by omega) (by omega))))
              else
                (if h : i < 63317 then (if h : i < 63181 then (if h : i < 63162 then checkRangeFast_sound m5i_pe_chk_843 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_844 (by omega) (by omega)) else (if h : i < 63199 then checkRangeFast_sound m5i_pe_chk_845 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_846 (by omega) (by omega))) else (if h : i < 63489 then (if h : i < 63438 then checkRangeFast_sound m5i_pe_chk_847 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_848 (by omega) (by omega)) else (if h : i < 63523 then checkRangeFast_sound m5i_pe_chk_849 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_850 (by omega) (by omega))))
            else
              if h : i < 64252 then
                (if h : i < 63914 then (if h : i < 63701 then checkRangeFast_sound m5i_pe_chk_851 (by omega) (by omega) else (if h : i < 63819 then checkRangeFast_sound m5i_pe_chk_852 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_853 (by omega) (by omega))) else (if h : i < 64020 then (if h : i < 63972 then checkRangeFast_sound m5i_pe_chk_854 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_855 (by omega) (by omega)) else (if h : i < 64152 then checkRangeFast_sound m5i_pe_chk_856 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_857 (by omega) (by omega))))
              else
                (if h : i < 64465 then (if h : i < 64323 then (if h : i < 64300 then checkRangeFast_sound m5i_pe_chk_858 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_859 (by omega) (by omega)) else (if h : i < 64344 then checkRangeFast_sound m5i_pe_chk_860 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_861 (by omega) (by omega))) else (if h : i < 64586 then (if h : i < 64543 then checkRangeFast_sound m5i_pe_chk_862 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_863 (by omega) (by omega)) else (if h : i < 64713 then checkRangeFast_sound m5i_pe_chk_864 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_865 (by omega) (by omega))))
          else
            if h : i < 65952 then
              if h : i < 65287 then
                (if h : i < 64938 then (if h : i < 64863 then checkRangeFast_sound m5i_pe_chk_866 (by omega) (by omega) else (if h : i < 64907 then checkRangeFast_sound m5i_pe_chk_867 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_868 (by omega) (by omega))) else (if h : i < 65114 then (if h : i < 65029 then checkRangeFast_sound m5i_pe_chk_869 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_870 (by omega) (by omega)) else (if h : i < 65153 then checkRangeFast_sound m5i_pe_chk_871 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_872 (by omega) (by omega))))
              else
                (if h : i < 65701 then (if h : i < 65526 then (if h : i < 65423 then checkRangeFast_sound m5i_pe_chk_873 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_874 (by omega) (by omega)) else (if h : i < 65566 then checkRangeFast_sound m5i_pe_chk_875 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_876 (by omega) (by omega))) else (if h : i < 65795 then (if h : i < 65760 then checkRangeFast_sound m5i_pe_chk_877 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_878 (by omega) (by omega)) else (if h : i < 65822 then checkRangeFast_sound m5i_pe_chk_879 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_880 (by omega) (by omega))))
            else
              if h : i < 66537 then
                (if h : i < 66093 then (if h : i < 66018 then checkRangeFast_sound m5i_pe_chk_881 (by omega) (by omega) else (if h : i < 66067 then checkRangeFast_sound m5i_pe_chk_882 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_883 (by omega) (by omega))) else (if h : i < 66332 then (if h : i < 66213 then checkRangeFast_sound m5i_pe_chk_884 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_885 (by omega) (by omega)) else (if h : i < 66438 then checkRangeFast_sound m5i_pe_chk_886 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_887 (by omega) (by omega))))
              else
                (if h : i < 66778 then (if h : i < 66701 then (if h : i < 66586 then checkRangeFast_sound m5i_pe_chk_888 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_889 (by omega) (by omega)) else (if h : i < 66748 then checkRangeFast_sound m5i_pe_chk_890 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_891 (by omega) (by omega))) else (if h : i < 66945 then (if h : i < 66864 then checkRangeFast_sound m5i_pe_chk_892 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_893 (by omega) (by omega)) else (if h : i < 67038 then checkRangeFast_sound m5i_pe_chk_894 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_895 (by omega) (by omega))))
        else
          if h : i < 69034 then
            if h : i < 67988 then
              if h : i < 67596 then
                (if h : i < 67348 then (if h : i < 67116 then checkRangeFast_sound m5i_pe_chk_896 (by omega) (by omega) else (if h : i < 67246 then checkRangeFast_sound m5i_pe_chk_897 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_898 (by omega) (by omega))) else (if h : i < 67448 then (if h : i < 67402 then checkRangeFast_sound m5i_pe_chk_899 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_900 (by omega) (by omega)) else (if h : i < 67560 then checkRangeFast_sound m5i_pe_chk_901 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_902 (by omega) (by omega))))
              else
                (if h : i < 67767 then (if h : i < 67639 then (if h : i < 67618 then checkRangeFast_sound m5i_pe_chk_903 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_904 (by omega) (by omega)) else (if h : i < 67686 then checkRangeFast_sound m5i_pe_chk_905 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_906 (by omega) (by omega))) else (if h : i < 67818 then (if h : i < 67792 then checkRangeFast_sound m5i_pe_chk_907 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_908 (by omega) (by omega)) else (if h : i < 67906 then checkRangeFast_sound m5i_pe_chk_909 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_910 (by omega) (by omega))))
            else
              if h : i < 68644 then
                (if h : i < 68267 then (if h : i < 68029 then checkRangeFast_sound m5i_pe_chk_911 (by omega) (by omega) else (if h : i < 68189 then checkRangeFast_sound m5i_pe_chk_912 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_913 (by omega) (by omega))) else (if h : i < 68488 then (if h : i < 68415 then checkRangeFast_sound m5i_pe_chk_914 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_915 (by omega) (by omega)) else (if h : i < 68578 then checkRangeFast_sound m5i_pe_chk_916 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_917 (by omega) (by omega))))
              else
                (if h : i < 68846 then (if h : i < 68707 then (if h : i < 68675 then checkRangeFast_sound m5i_pe_chk_918 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_919 (by omega) (by omega)) else (if h : i < 68802 then checkRangeFast_sound m5i_pe_chk_920 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_921 (by omega) (by omega))) else (if h : i < 68933 then (if h : i < 68878 then checkRangeFast_sound m5i_pe_chk_922 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_923 (by omega) (by omega)) else (if h : i < 69000 then checkRangeFast_sound m5i_pe_chk_924 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_925 (by omega) (by omega))))
          else
            if h : i < 69666 then
              if h : i < 69275 then
                (if h : i < 69089 then (if h : i < 69054 then checkRangeFast_sound m5i_pe_chk_926 (by omega) (by omega) else (if h : i < 69072 then checkRangeFast_sound m5i_pe_chk_927 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_928 (by omega) (by omega))) else (if h : i < 69207 then (if h : i < 69145 then checkRangeFast_sound m5i_pe_chk_929 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_930 (by omega) (by omega)) else (if h : i < 69244 then checkRangeFast_sound m5i_pe_chk_931 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_932 (by omega) (by omega))))
              else
                (if h : i < 69433 then (if h : i < 69392 then (if h : i < 69356 then checkRangeFast_sound m5i_pe_chk_933 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_934 (by omega) (by omega)) else (if h : i < 69414 then checkRangeFast_sound m5i_pe_chk_935 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_936 (by omega) (by omega))) else (if h : i < 69470 then (if h : i < 69451 then checkRangeFast_sound m5i_pe_chk_937 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_938 (by omega) (by omega)) else (if h : i < 69613 then checkRangeFast_sound m5i_pe_chk_939 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_940 (by omega) (by omega))))
            else
              if h : i < 70234 then
                (if h : i < 69972 then (if h : i < 69800 then checkRangeFast_sound m5i_pe_chk_941 (by omega) (by omega) else (if h : i < 69895 then checkRangeFast_sound m5i_pe_chk_942 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_943 (by omega) (by omega))) else (if h : i < 70059 then (if h : i < 70021 then checkRangeFast_sound m5i_pe_chk_944 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_945 (by omega) (by omega)) else (if h : i < 70161 then checkRangeFast_sound m5i_pe_chk_946 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_947 (by omega) (by omega))))
              else
                (if h : i < 70342 then (if h : i < 70303 then (if h : i < 70272 then checkRangeFast_sound m5i_pe_chk_948 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_949 (by omega) (by omega)) else (if h : i < 70323 then checkRangeFast_sound m5i_pe_chk_950 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_951 (by omega) (by omega))) else (if h : i < 70424 then (if h : i < 70358 then checkRangeFast_sound m5i_pe_chk_952 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_953 (by omega) (by omega)) else (if h : i < 70626 then checkRangeFast_sound m5i_pe_chk_954 (by omega) (by omega) else checkRangeFast_sound m5i_pe_chk_955 (by omega) (by omega))))

private theorem m5i_node_all : ∀ i < 782280, (m5i_checkNodeAll) i = true := fun i hi =>
  if h : i < 240192 then
    if h : i < 87350 then
      if h : i < 31194 then
        if h : i < 15610 then
          if h : i < 7291 then
            if h : i < 3601 then
              (if h : i < 1765 then (if h : i < 758 then checkRangeFast_sound m5i_node_chk_0 (by omega) (by omega) else (if h : i < 1289 then checkRangeFast_sound m5i_node_chk_1 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_2 (by omega) (by omega))) else (if h : i < 2683 then (if h : i < 2224 then checkRangeFast_sound m5i_node_chk_3 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_4 (by omega) (by omega)) else (if h : i < 3142 then checkRangeFast_sound m5i_node_chk_5 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_6 (by omega) (by omega))))
            else
              (if h : i < 5455 then (if h : i < 4519 then (if h : i < 4060 then checkRangeFast_sound m5i_node_chk_7 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_8 (by omega) (by omega)) else (if h : i < 4997 then checkRangeFast_sound m5i_node_chk_9 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_10 (by omega) (by omega))) else (if h : i < 6373 then (if h : i < 5914 then checkRangeFast_sound m5i_node_chk_11 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_12 (by omega) (by omega)) else (if h : i < 6832 then checkRangeFast_sound m5i_node_chk_13 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_14 (by omega) (by omega))))
          else
            if h : i < 10522 then
              (if h : i < 8668 then (if h : i < 7750 then checkRangeFast_sound m5i_node_chk_15 (by omega) (by omega) else (if h : i < 8209 then checkRangeFast_sound m5i_node_chk_16 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_17 (by omega) (by omega))) else (if h : i < 9586 then (if h : i < 9127 then checkRangeFast_sound m5i_node_chk_18 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_19 (by omega) (by omega)) else (if h : i < 10064 then checkRangeFast_sound m5i_node_chk_20 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_21 (by omega) (by omega))))
            else
              (if h : i < 13446 then (if h : i < 12181 then (if h : i < 11107 then checkRangeFast_sound m5i_node_chk_22 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_23 (by omega) (by omega)) else (if h : i < 12825 then checkRangeFast_sound m5i_node_chk_24 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_25 (by omega) (by omega))) else (if h : i < 14691 then (if h : i < 14232 then checkRangeFast_sound m5i_node_chk_26 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_27 (by omega) (by omega)) else (if h : i < 15150 then checkRangeFast_sound m5i_node_chk_28 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_29 (by omega) (by omega))))
        else
          if h : i < 23470 then
            if h : i < 18836 then
              (if h : i < 17000 then (if h : i < 16068 then checkRangeFast_sound m5i_node_chk_30 (by omega) (by omega) else (if h : i < 16527 then checkRangeFast_sound m5i_node_chk_31 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_32 (by omega) (by omega))) else (if h : i < 17919 then (if h : i < 17459 then checkRangeFast_sound m5i_node_chk_33 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_34 (by omega) (by omega)) else (if h : i < 18377 then checkRangeFast_sound m5i_node_chk_35 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_36 (by omega) (by omega))))
            else
              (if h : i < 20690 then (if h : i < 19773 then (if h : i < 19314 then checkRangeFast_sound m5i_node_chk_37 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_38 (by omega) (by omega)) else (if h : i < 20232 then checkRangeFast_sound m5i_node_chk_39 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_40 (by omega) (by omega))) else (if h : i < 21626 then (if h : i < 21149 then checkRangeFast_sound m5i_node_chk_41 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_42 (by omega) (by omega)) else (if h : i < 22358 then checkRangeFast_sound m5i_node_chk_43 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_44 (by omega) (by omega))))
          else
            if h : i < 27489 then
              (if h : i < 25653 then (if h : i < 23942 then checkRangeFast_sound m5i_node_chk_45 (by omega) (by omega) else (if h : i < 25194 then checkRangeFast_sound m5i_node_chk_46 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_47 (by omega) (by omega))) else (if h : i < 26571 then (if h : i < 26112 then checkRangeFast_sound m5i_node_chk_48 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_49 (by omega) (by omega)) else (if h : i < 27030 then checkRangeFast_sound m5i_node_chk_50 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_51 (by omega) (by omega))))
            else
              (if h : i < 29358 then (if h : i < 28421 then (if h : i < 27961 then checkRangeFast_sound m5i_node_chk_52 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_53 (by omega) (by omega)) else (if h : i < 28880 then checkRangeFast_sound m5i_node_chk_54 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_55 (by omega) (by omega))) else (if h : i < 30276 then (if h : i < 29817 then checkRangeFast_sound m5i_node_chk_56 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_57 (by omega) (by omega)) else (if h : i < 30736 then checkRangeFast_sound m5i_node_chk_58 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_59 (by omega) (by omega))))
      else
        if h : i < 54731 then
          if h : i < 40228 then
            if h : i < 35555 then
              (if h : i < 32622 then (if h : i < 31653 then checkRangeFast_sound m5i_node_chk_60 (by omega) (by omega) else (if h : i < 32130 then checkRangeFast_sound m5i_node_chk_61 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_62 (by omega) (by omega))) else (if h : i < 34637 then (if h : i < 34013 then checkRangeFast_sound m5i_node_chk_63 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_64 (by omega) (by omega)) else (if h : i < 35096 then checkRangeFast_sound m5i_node_chk_65 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_66 (by omega) (by omega))))
            else
              (if h : i < 37733 then (if h : i < 36603 then (if h : i < 36014 then checkRangeFast_sound m5i_node_chk_67 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_68 (by omega) (by omega)) else (if h : i < 37171 then checkRangeFast_sound m5i_node_chk_69 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_70 (by omega) (by omega))) else (if h : i < 38718 then (if h : i < 38259 then checkRangeFast_sound m5i_node_chk_71 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_72 (by omega) (by omega)) else (if h : i < 39401 then checkRangeFast_sound m5i_node_chk_73 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_74 (by omega) (by omega))))
          else
            if h : i < 47294 then
              (if h : i < 45323 then (if h : i < 42786 then checkRangeFast_sound m5i_node_chk_75 (by omega) (by omega) else (if h : i < 44117 then checkRangeFast_sound m5i_node_chk_76 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_77 (by omega) (by omega))) else (if h : i < 46308 then (if h : i < 45850 then checkRangeFast_sound m5i_node_chk_78 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_79 (by omega) (by omega)) else (if h : i < 46767 then checkRangeFast_sound m5i_node_chk_80 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_81 (by omega) (by omega))))
            else
              (if h : i < 49470 then (if h : i < 48485 then (if h : i < 47891 then checkRangeFast_sound m5i_node_chk_82 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_83 (by omega) (by omega)) else (if h : i < 49012 then checkRangeFast_sound m5i_node_chk_84 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_85 (by omega) (by omega))) else (if h : i < 50733 then (if h : i < 49996 then checkRangeFast_sound m5i_node_chk_86 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_87 (by omega) (by omega)) else (if h : i < 52882 then checkRangeFast_sound m5i_node_chk_88 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_89 (by omega) (by omega))))
        else
          if h : i < 70409 then
            if h : i < 60646 then
              (if h : i < 57675 then (if h : i < 56083 then checkRangeFast_sound m5i_node_chk_90 (by omega) (by omega) else (if h : i < 56886 then checkRangeFast_sound m5i_node_chk_91 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_92 (by omega) (by omega))) else (if h : i < 59028 then (if h : i < 58348 then checkRangeFast_sound m5i_node_chk_93 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_94 (by omega) (by omega)) else (if h : i < 59819 then checkRangeFast_sound m5i_node_chk_95 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_96 (by omega) (by omega))))
            else
              (if h : i < 66828 then (if h : i < 63747 then (if h : i < 61598 then checkRangeFast_sound m5i_node_chk_97 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_98 (by omega) (by omega)) else (if h : i < 65596 then checkRangeFast_sound m5i_node_chk_99 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_100 (by omega) (by omega))) else (if h : i < 69053 then (if h : i < 68455 then checkRangeFast_sound m5i_node_chk_101 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_102 (by omega) (by omega)) else (if h : i < 69809 then checkRangeFast_sound m5i_node_chk_103 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_104 (by omega) (by omega))))
          else
            if h : i < 77629 then
              (if h : i < 73013 then (if h : i < 71218 then checkRangeFast_sound m5i_node_chk_105 (by omega) (by omega) else (if h : i < 72115 then checkRangeFast_sound m5i_node_chk_106 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_107 (by omega) (by omega))) else (if h : i < 74612 then (if h : i < 73824 then checkRangeFast_sound m5i_node_chk_108 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_109 (by omega) (by omega)) else (if h : i < 76086 then checkRangeFast_sound m5i_node_chk_110 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_111 (by omega) (by omega))))
            else
              (if h : i < 81080 then (if h : i < 79153 then (if h : i < 78438 then checkRangeFast_sound m5i_node_chk_112 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_113 (by omega) (by omega)) else (if h : i < 80199 then checkRangeFast_sound m5i_node_chk_114 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_115 (by omega) (by omega))) else (if h : i < 82895 then (if h : i < 81907 then checkRangeFast_sound m5i_node_chk_116 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_117 (by omega) (by omega)) else (if h : i < 85648 then checkRangeFast_sound m5i_node_chk_118 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_119 (by omega) (by omega))))
    else
      if h : i < 160219 then
        if h : i < 122465 then
          if h : i < 102465 then
            if h : i < 93049 then
              (if h : i < 89483 then (if h : i < 88195 then checkRangeFast_sound m5i_node_chk_120 (by omega) (by omega) else (if h : i < 88683 then checkRangeFast_sound m5i_node_chk_121 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_122 (by omega) (by omega))) else (if h : i < 91243 then (if h : i < 90272 then checkRangeFast_sound m5i_node_chk_123 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_124 (by omega) (by omega)) else (if h : i < 92226 then checkRangeFast_sound m5i_node_chk_125 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_126 (by omega) (by omega))))
            else
              (if h : i < 99255 then (if h : i < 97723 then (if h : i < 94726 then checkRangeFast_sound m5i_node_chk_127 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_128 (by omega) (by omega)) else (if h : i < 98797 then checkRangeFast_sound m5i_node_chk_129 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_130 (by omega) (by omega))) else (if h : i < 100698 then (if h : i < 99925 then checkRangeFast_sound m5i_node_chk_131 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_132 (by omega) (by omega)) else (if h : i < 101545 then checkRangeFast_sound m5i_node_chk_133 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_134 (by omega) (by omega))))
          else
            if h : i < 111978 then
              (if h : i < 106793 then (if h : i < 103394 then checkRangeFast_sound m5i_node_chk_135 (by omega) (by omega) else (if h : i < 104456 then checkRangeFast_sound m5i_node_chk_136 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_137 (by omega) (by omega))) else (if h : i < 110377 then (if h : i < 108950 then checkRangeFast_sound m5i_node_chk_138 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_139 (by omega) (by omega)) else (if h : i < 111187 then checkRangeFast_sound m5i_node_chk_140 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_141 (by omega) (by omega))))
            else
              (if h : i < 116295 then (if h : i < 113831 then (if h : i < 112948 then checkRangeFast_sound m5i_node_chk_142 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_143 (by omega) (by omega)) else (if h : i < 114658 then checkRangeFast_sound m5i_node_chk_144 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_145 (by omega) (by omega))) else (if h : i < 120877 then (if h : i < 119292 then checkRangeFast_sound m5i_node_chk_146 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_147 (by omega) (by omega)) else (if h : i < 121694 then checkRangeFast_sound m5i_node_chk_148 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_149 (by omega) (by omega))))
        else
          if h : i < 142805 then
            if h : i < 132212 then
              (if h : i < 125162 then (if h : i < 123472 then checkRangeFast_sound m5i_node_chk_150 (by omega) (by omega) else (if h : i < 124417 then checkRangeFast_sound m5i_node_chk_151 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_152 (by omega) (by omega))) else (if h : i < 128773 then (if h : i < 126305 then checkRangeFast_sound m5i_node_chk_153 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_154 (by omega) (by omega)) else (if h : i < 130744 then checkRangeFast_sound m5i_node_chk_155 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_156 (by omega) (by omega))))
            else
              (if h : i < 135755 then (if h : i < 133745 then (if h : i < 132954 then checkRangeFast_sound m5i_node_chk_157 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_158 (by omega) (by omega)) else (if h : i < 134713 then checkRangeFast_sound m5i_node_chk_159 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_160 (by omega) (by omega))) else (if h : i < 138255 then (if h : i < 136578 then checkRangeFast_sound m5i_node_chk_161 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_162 (by omega) (by omega)) else (if h : i < 141246 then checkRangeFast_sound m5i_node_chk_163 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_164 (by omega) (by omega))))
          else
            if h : i < 150739 then
              (if h : i < 145375 then (if h : i < 143544 then checkRangeFast_sound m5i_node_chk_165 (by omega) (by omega) else (if h : i < 144245 then checkRangeFast_sound m5i_node_chk_166 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_167 (by omega) (by omega))) else (if h : i < 147082 then (if h : i < 146255 then checkRangeFast_sound m5i_node_chk_168 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_169 (by omega) (by omega)) else (if h : i < 148070 then checkRangeFast_sound m5i_node_chk_170 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_171 (by omega) (by omega))))
            else
              (if h : i < 155576 then (if h : i < 154119 then (if h : i < 152535 then checkRangeFast_sound m5i_node_chk_172 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_173 (by omega) (by omega)) else (if h : i < 154875 then checkRangeFast_sound m5i_node_chk_174 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_175 (by omega) (by omega))) else (if h : i < 157586 then (if h : i < 156521 then checkRangeFast_sound m5i_node_chk_176 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_177 (by omega) (by omega)) else (if h : i < 158431 then checkRangeFast_sound m5i_node_chk_178 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_179 (by omega) (by omega))))
      else
        if h : i < 199266 then
          if h : i < 179353 then
            if h : i < 168847 then
              (if h : i < 165378 then (if h : i < 163044 then checkRangeFast_sound m5i_node_chk_180 (by omega) (by omega) else (if h : i < 164569 then checkRangeFast_sound m5i_node_chk_181 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_182 (by omega) (by omega))) else (if h : i < 167139 then (if h : i < 166169 then checkRangeFast_sound m5i_node_chk_183 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_184 (by omega) (by omega)) else (if h : i < 168020 then checkRangeFast_sound m5i_node_chk_185 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_186 (by omega) (by omega))))
            else
              (if h : i < 175884 then (if h : i < 172708 then (if h : i < 169837 then checkRangeFast_sound m5i_node_chk_187 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_188 (by omega) (by omega)) else (if h : i < 174324 then checkRangeFast_sound m5i_node_chk_189 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_190 (by omega) (by omega))) else (if h : i < 177503 then (if h : i < 176658 then checkRangeFast_sound m5i_node_chk_191 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_192 (by omega) (by omega)) else (if h : i < 178419 then checkRangeFast_sound m5i_node_chk_193 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_194 (by omega) (by omega))))
          else
            if h : i < 188905 then
              (if h : i < 184836 then (if h : i < 180198 then checkRangeFast_sound m5i_node_chk_195 (by omega) (by omega) else (if h : i < 182198 then checkRangeFast_sound m5i_node_chk_196 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_197 (by omega) (by omega))) else (if h : i < 187144 then (if h : i < 186336 then checkRangeFast_sound m5i_node_chk_198 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_199 (by omega) (by omega)) else (if h : i < 187935 then checkRangeFast_sound m5i_node_chk_200 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_201 (by omega) (by omega))))
            else
              (if h : i < 194675 then (if h : i < 190613 then (if h : i < 189786 then checkRangeFast_sound m5i_node_chk_202 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_203 (by omega) (by omega)) else (if h : i < 191679 then checkRangeFast_sound m5i_node_chk_204 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_205 (by omega) (by omega))) else (if h : i < 197648 then (if h : i < 196259 then checkRangeFast_sound m5i_node_chk_206 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_207 (by omega) (by omega)) else (if h : i < 198421 then checkRangeFast_sound m5i_node_chk_208 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_209 (by omega) (by omega))))
        else
          if h : i < 219414 then
            if h : i < 208909 then
              (if h : i < 201961 then (if h : i < 200182 then checkRangeFast_sound m5i_node_chk_210 (by omega) (by omega) else (if h : i < 201117 then checkRangeFast_sound m5i_node_chk_211 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_212 (by omega) (by omega))) else (if h : i < 206625 then (if h : i < 204158 then checkRangeFast_sound m5i_node_chk_213 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_214 (by omega) (by omega)) else (if h : i < 208099 then checkRangeFast_sound m5i_node_chk_215 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_216 (by omega) (by omega))))
            else
              (if h : i < 212377 then (if h : i < 210670 then (if h : i < 209700 then checkRangeFast_sound m5i_node_chk_217 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_218 (by omega) (by omega)) else (if h : i < 211550 then checkRangeFast_sound m5i_node_chk_219 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_220 (by omega) (by omega))) else (if h : i < 216642 then (if h : i < 213646 then checkRangeFast_sound m5i_node_chk_221 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_222 (by omega) (by omega)) else (if h : i < 218226 then checkRangeFast_sound m5i_node_chk_223 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_224 (by omega) (by omega))))
          else
            if h : i < 229864 then
              (if h : i < 222881 then (if h : i < 221031 then (if h : i < 220186 then checkRangeFast_sound m5i_node_chk_225 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_226 (by omega) (by omega)) else (if h : i < 221947 then checkRangeFast_sound m5i_node_chk_227 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_228 (by omega) (by omega))) else (if h : i < 226120 then (if h : i < 223784 then checkRangeFast_sound m5i_node_chk_229 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_230 (by omega) (by omega)) else (if h : i < 228417 then checkRangeFast_sound m5i_node_chk_231 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_232 (by omega) (by omega))))
            else
              (if h : i < 233315 then (if h : i < 231464 then (if h : i < 230673 then checkRangeFast_sound m5i_node_chk_233 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_234 (by omega) (by omega)) else (if h : i < 232434 then checkRangeFast_sound m5i_node_chk_235 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_236 (by omega) (by omega))) else (if h : i < 235612 then (if h : i < 234142 then checkRangeFast_sound m5i_node_chk_237 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_238 (by omega) (by omega)) else (if h : i < 238608 then checkRangeFast_sound m5i_node_chk_239 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_240 (by omega) (by omega))))
  else
    if h : i < 479142 then
      if h : i < 337210 then
        if h : i < 278449 then
          if h : i < 258706 then
            if h : i < 248077 then
              (if h : i < 242803 then (if h : i < 241177 then checkRangeFast_sound m5i_node_chk_241 (by omega) (by omega) else (if h : i < 241951 then checkRangeFast_sound m5i_node_chk_242 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_243 (by omega) (by omega))) else (if h : i < 244645 then (if h : i < 243731 then checkRangeFast_sound m5i_node_chk_244 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_245 (by omega) (by omega)) else (if h : i < 245741 then checkRangeFast_sound m5i_node_chk_246 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_247 (by omega) (by omega))))
            else
              (if h : i < 253625 then (if h : i < 251629 then (if h : i < 250203 then checkRangeFast_sound m5i_node_chk_248 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_249 (by omega) (by omega)) else (if h : i < 252780 then checkRangeFast_sound m5i_node_chk_250 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_251 (by omega) (by omega))) else (if h : i < 255475 then (if h : i < 254541 then checkRangeFast_sound m5i_node_chk_252 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_253 (by omega) (by omega)) else (if h : i < 256370 then checkRangeFast_sound m5i_node_chk_254 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_255 (by omega) (by omega))))
          else
            if h : i < 267150 then
              (if h : i < 263610 then (if h : i < 261009 then checkRangeFast_sound m5i_node_chk_256 (by omega) (by omega) else (if h : i < 262457 then checkRangeFast_sound m5i_node_chk_257 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_258 (by omega) (by omega))) else (if h : i < 265371 then (if h : i < 264455 then checkRangeFast_sound m5i_node_chk_259 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_260 (by omega) (by omega)) else (if h : i < 266306 then checkRangeFast_sound m5i_node_chk_261 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_262 (by omega) (by omega))))
            else
              (if h : i < 274620 then (if h : i < 271813 then (if h : i < 269339 then checkRangeFast_sound m5i_node_chk_263 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_264 (by omega) (by omega)) else (if h : i < 273920 then checkRangeFast_sound m5i_node_chk_265 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_266 (by omega) (by omega))) else (if h : i < 276634 then (if h : i < 275754 then checkRangeFast_sound m5i_node_chk_267 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_268 (by omega) (by omega)) else (if h : i < 277457 then checkRangeFast_sound m5i_node_chk_269 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_270 (by omega) (by omega))))
        else
          if h : i < 304511 then
            if h : i < 288461 then
              (if h : i < 284992 then (if h : i < 281109 then checkRangeFast_sound m5i_node_chk_271 (by omega) (by omega) else (if h : i < 282912 then checkRangeFast_sound m5i_node_chk_272 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_273 (by omega) (by omega))) else (if h : i < 286753 then (if h : i < 285783 then checkRangeFast_sound m5i_node_chk_274 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_275 (by omega) (by omega)) else (if h : i < 287634 then checkRangeFast_sound m5i_node_chk_276 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_277 (by omega) (by omega))))
            else
              (if h : i < 295102 then (if h : i < 292889 then (if h : i < 289893 then checkRangeFast_sound m5i_node_chk_278 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_279 (by omega) (by omega)) else (if h : i < 294345 then checkRangeFast_sound m5i_node_chk_280 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_281 (by omega) (by omega))) else (if h : i < 299337 then (if h : i < 296560 then checkRangeFast_sound m5i_node_chk_282 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_283 (by omega) (by omega)) else (if h : i < 302332 then checkRangeFast_sound m5i_node_chk_284 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_285 (by omega) (by omega))))
          else
            if h : i < 318603 then
              (if h : i < 310284 then (if h : i < 306016 then checkRangeFast_sound m5i_node_chk_286 (by omega) (by omega) else (if h : i < 307499 then checkRangeFast_sound m5i_node_chk_287 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_288 (by omega) (by omega))) else (if h : i < 315397 then (if h : i < 313279 then checkRangeFast_sound m5i_node_chk_289 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_290 (by omega) (by omega)) else (if h : i < 316966 then checkRangeFast_sound m5i_node_chk_291 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_292 (by omega) (by omega))))
            else
              (if h : i < 327967 then (if h : i < 324383 then (if h : i < 321388 then checkRangeFast_sound m5i_node_chk_293 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_294 (by omega) (by omega)) else (if h : i < 326324 then checkRangeFast_sound m5i_node_chk_295 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_296 (by omega) (by omega))) else (if h : i < 332342 then (if h : i < 329557 then checkRangeFast_sound m5i_node_chk_297 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_298 (by omega) (by omega)) else (if h : i < 335337 then checkRangeFast_sound m5i_node_chk_299 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_300 (by omega) (by omega))))
      else
        if h : i < 406955 then
          if h : i < 371340 then
            if h : i < 352672 then
              (if h : i < 344595 then (if h : i < 339025 then checkRangeFast_sound m5i_node_chk_301 (by omega) (by omega) else (if h : i < 341740 then checkRangeFast_sound m5i_node_chk_302 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_303 (by omega) (by omega))) else (if h : i < 349263 then (if h : i < 347590 then checkRangeFast_sound m5i_node_chk_304 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_305 (by omega) (by omega)) else (if h : i < 350072 then checkRangeFast_sound m5i_node_chk_306 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_307 (by omega) (by omega))))
            else
              (if h : i < 361874 then (if h : i < 358546 then (if h : i < 355551 then checkRangeFast_sound m5i_node_chk_308 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_309 (by omega) (by omega)) else (if h : i < 360391 then checkRangeFast_sound m5i_node_chk_310 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_311 (by omega) (by omega))) else (if h : i < 367654 then (if h : i < 364659 then checkRangeFast_sound m5i_node_chk_312 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_313 (by omega) (by omega)) else (if h : i < 369734 then checkRangeFast_sound m5i_node_chk_314 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_315 (by omega) (by omega))))
          else
            if h : i < 388144 then
              (if h : i < 378757 then (if h : i < 372977 then checkRangeFast_sound m5i_node_chk_316 (by omega) (by omega) else (if h : i < 375762 then checkRangeFast_sound m5i_node_chk_317 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_318 (by omega) (by omega))) else (if h : i < 382444 then (if h : i < 380661 then checkRangeFast_sound m5i_node_chk_319 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_320 (by omega) (by omega)) else (if h : i < 385187 then checkRangeFast_sound m5i_node_chk_321 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_322 (by omega) (by omega))))
            else
              (if h : i < 397533 then (if h : i < 392736 then (if h : i < 391139 then checkRangeFast_sound m5i_node_chk_323 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_324 (by omega) (by omega)) else (if h : i < 394584 then checkRangeFast_sound m5i_node_chk_325 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_326 (by omega) (by omega))) else (if h : i < 402400 then (if h : i < 400528 then checkRangeFast_sound m5i_node_chk_327 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_328 (by omega) (by omega)) else (if h : i < 404212 then checkRangeFast_sound m5i_node_chk_329 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_330 (by omega) (by omega))))
        else
          if h : i < 444074 then
            if h : i < 424143 then
              (if h : i < 414472 then (if h : i < 409912 then checkRangeFast_sound m5i_node_chk_331 (by omega) (by omega) else (if h : i < 412879 then checkRangeFast_sound m5i_node_chk_332 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_333 (by omega) (by omega))) else (if h : i < 419306 then (if h : i < 416357 then checkRangeFast_sound m5i_node_chk_334 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_335 (by omega) (by omega)) else (if h : i < 422301 then checkRangeFast_sound m5i_node_chk_336 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_337 (by omega) (by omega))))
            else
              (if h : i < 434627 then (if h : i < 428725 then (if h : i < 425990 then checkRangeFast_sound m5i_node_chk_338 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_339 (by omega) (by omega)) else (if h : i < 431690 then checkRangeFast_sound m5i_node_chk_340 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_341 (by omega) (by omega))) else (if h : i < 438130 then (if h : i < 436209 then checkRangeFast_sound m5i_node_chk_342 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_343 (by omega) (by omega)) else (if h : i < 441079 then checkRangeFast_sound m5i_node_chk_344 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_345 (by omega) (by omega))))
          else
            if h : i < 459897 then
              (if h : i < 450493 then (if h : i < 445911 then checkRangeFast_sound m5i_node_chk_346 (by omega) (by omega) else (if h : i < 447758 then checkRangeFast_sound m5i_node_chk_347 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_348 (by omega) (by omega))) else (if h : i < 456367 then (if h : i < 453458 then checkRangeFast_sound m5i_node_chk_349 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_350 (by omega) (by omega)) else (if h : i < 457944 then checkRangeFast_sound m5i_node_chk_351 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_352 (by omega) (by omega))))
            else
              (if h : i < 469525 then (if h : i < 465841 then (if h : i < 462846 then checkRangeFast_sound m5i_node_chk_353 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_354 (by omega) (by omega)) else (if h : i < 467678 then checkRangeFast_sound m5i_node_chk_355 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_356 (by omega) (by omega))) else (if h : i < 475225 then (if h : i < 472260 then checkRangeFast_sound m5i_node_chk_357 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_358 (by omega) (by omega)) else (if h : i < 478087 then checkRangeFast_sound m5i_node_chk_359 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_360 (by omega) (by omega))))
    else
      if h : i < 623793 then
        if h : i < 551386 then
          if h : i < 514300 then
            if h : i < 495482 then
              (if h : i < 486091 then (if h : i < 480391 then checkRangeFast_sound m5i_node_chk_361 (by omega) (by omega) else (if h : i < 483126 then checkRangeFast_sound m5i_node_chk_362 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_363 (by omega) (by omega))) else (if h : i < 490545 then (if h : i < 488973 then checkRangeFast_sound m5i_node_chk_364 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_365 (by omega) (by omega)) else (if h : i < 492533 then checkRangeFast_sound m5i_node_chk_366 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_367 (by omega) (by omega))))
            else
              (if h : i < 504896 then (if h : i < 500314 then (if h : i < 498477 then checkRangeFast_sound m5i_node_chk_368 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_369 (by omega) (by omega)) else (if h : i < 502161 then checkRangeFast_sound m5i_node_chk_370 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_371 (by omega) (by omega))) else (if h : i < 510713 then (if h : i < 507861 then checkRangeFast_sound m5i_node_chk_372 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_373 (by omega) (by omega)) else (if h : i < 512281 then checkRangeFast_sound m5i_node_chk_374 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_375 (by omega) (by omega))))
          else
            if h : i < 532453 then
              (if h : i < 522081 then (if h : i < 517249 then checkRangeFast_sound m5i_node_chk_376 (by omega) (by omega) else (if h : i < 520244 then checkRangeFast_sound m5i_node_chk_377 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_378 (by omega) (by omega))) else (if h : i < 526664 then (if h : i < 523905 then checkRangeFast_sound m5i_node_chk_379 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_380 (by omega) (by omega)) else (if h : i < 529629 then checkRangeFast_sound m5i_node_chk_381 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_382 (by omega) (by omega))))
            else
              (if h : i < 542006 then (if h : i < 536064 then (if h : i < 534016 then checkRangeFast_sound m5i_node_chk_383 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_384 (by omega) (by omega)) else (if h : i < 539012 then checkRangeFast_sound m5i_node_chk_385 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_386 (by omega) (by omega))) else (if h : i < 545641 then (if h : i < 543842 then checkRangeFast_sound m5i_node_chk_387 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_388 (by omega) (by omega)) else (if h : i < 548422 then checkRangeFast_sound m5i_node_chk_389 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_390 (by omega) (by omega))))
        else
          if h : i < 587361 then
            if h : i < 567376 then
              (if h : i < 557819 then (if h : i < 554190 then checkRangeFast_sound m5i_node_chk_391 (by omega) (by omega) else (if h : i < 555749 then checkRangeFast_sound m5i_node_chk_392 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_393 (by omega) (by omega))) else (if h : i < 563761 then (if h : i < 560767 then checkRangeFast_sound m5i_node_chk_394 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_395 (by omega) (by omega)) else (if h : i < 565597 then checkRangeFast_sound m5i_node_chk_396 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_397 (by omega) (by omega))))
            else
              (if h : i < 577484 then (if h : i < 573143 then (if h : i < 570179 then checkRangeFast_sound m5i_node_chk_398 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_399 (by omega) (by omega)) else (if h : i < 575927 then checkRangeFast_sound m5i_node_chk_400 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_401 (by omega) (by omega))) else (if h : i < 582531 then (if h : i < 579583 then checkRangeFast_sound m5i_node_chk_402 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_403 (by omega) (by omega)) else (if h : i < 585525 then checkRangeFast_sound m5i_node_chk_404 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_405 (by omega) (by omega))))
          else
            if h : i < 603954 then
              (if h : i < 594907 then (if h : i < 589114 then checkRangeFast_sound m5i_node_chk_406 (by omega) (by omega) else (if h : i < 591943 then checkRangeFast_sound m5i_node_chk_407 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_408 (by omega) (by omega))) else (if h : i < 598681 then (if h : i < 597645 then checkRangeFast_sound m5i_node_chk_409 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_410 (by omega) (by omega)) else (if h : i < 600982 then checkRangeFast_sound m5i_node_chk_411 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_412 (by omega) (by omega))))
            else
              (if h : i < 613351 then (if h : i < 608832 then (if h : i < 606948 then checkRangeFast_sound m5i_node_chk_413 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_414 (by omega) (by omega)) else (if h : i < 610645 then checkRangeFast_sound m5i_node_chk_415 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_416 (by omega) (by omega))) else (if h : i < 619199 then (if h : i < 616205 then checkRangeFast_sound m5i_node_chk_417 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_418 (by omega) (by omega)) else (if h : i < 621035 then checkRangeFast_sound m5i_node_chk_419 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_420 (by omega) (by omega))))
      else
        if h : i < 701813 then
          if h : i < 663275 then
            if h : i < 642155 then
              (if h : i < 631595 then (if h : i < 626765 then checkRangeFast_sound m5i_node_chk_421 (by omega) (by omega) else (if h : i < 629759 then checkRangeFast_sound m5i_node_chk_422 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_423 (by omega) (by omega))) else (if h : i < 637325 then (if h : i < 634353 then checkRangeFast_sound m5i_node_chk_424 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_425 (by omega) (by omega)) else (if h : i < 640319 then checkRangeFast_sound m5i_node_chk_426 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_427 (by omega) (by omega))))
            else
              (if h : i < 652715 then (if h : i < 647885 then (if h : i < 644913 then checkRangeFast_sound m5i_node_chk_428 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_429 (by omega) (by omega)) else (if h : i < 650879 then checkRangeFast_sound m5i_node_chk_430 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_431 (by omega) (by omega))) else (if h : i < 658445 then (if h : i < 655473 then checkRangeFast_sound m5i_node_chk_432 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_433 (by omega) (by omega)) else (if h : i < 661439 then checkRangeFast_sound m5i_node_chk_434 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_435 (by omega) (by omega))))
          else
            if h : i < 682559 then
              (if h : i < 671999 then (if h : i < 666033 then checkRangeFast_sound m5i_node_chk_436 (by omega) (by omega) else (if h : i < 669005 then checkRangeFast_sound m5i_node_chk_437 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_438 (by omega) (by omega))) else (if h : i < 676615 then (if h : i < 673986 then checkRangeFast_sound m5i_node_chk_439 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_440 (by omega) (by omega)) else (if h : i < 679565 then checkRangeFast_sound m5i_node_chk_441 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_442 (by omega) (by omega))))
            else
              (if h : i < 692187 then (if h : i < 686255 then (if h : i < 684773 then checkRangeFast_sound m5i_node_chk_443 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_444 (by omega) (by omega)) else (if h : i < 689209 then checkRangeFast_sound m5i_node_chk_445 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_446 (by omega) (by omega))) else (if h : i < 696930 then (if h : i < 695180 then checkRangeFast_sound m5i_node_chk_447 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_448 (by omega) (by omega)) else (if h : i < 698844 then checkRangeFast_sound m5i_node_chk_449 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_450 (by omega) (by omega))))
        else
          if h : i < 739852 then
            if h : i < 718733 then
              (if h : i < 708486 then (if h : i < 704806 then checkRangeFast_sound m5i_node_chk_451 (by omega) (by omega) else (if h : i < 706641 then checkRangeFast_sound m5i_node_chk_452 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_453 (by omega) (by omega))) else (if h : i < 714424 then (if h : i < 711439 then checkRangeFast_sound m5i_node_chk_454 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_455 (by omega) (by omega)) else (if h : i < 717179 then checkRangeFast_sound m5i_node_chk_456 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_457 (by omega) (by omega))))
            else
              (if h : i < 729048 then (if h : i < 724044 then (if h : i < 721075 then checkRangeFast_sound m5i_node_chk_458 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_459 (by omega) (by omega)) else (if h : i < 727037 then checkRangeFast_sound m5i_node_chk_460 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_461 (by omega) (by omega))) else (if h : i < 734496 then (if h : i < 731503 then checkRangeFast_sound m5i_node_chk_462 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_463 (by omega) (by omega)) else (if h : i < 737489 then checkRangeFast_sound m5i_node_chk_464 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_465 (by omega) (by omega))))
          else
            if h : i < 761307 then
              (if h : i < 750657 then (if h : i < 744948 then (if h : i < 741955 then checkRangeFast_sound m5i_node_chk_466 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_467 (by omega) (by omega)) else (if h : i < 747941 then checkRangeFast_sound m5i_node_chk_468 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_469 (by omega) (by omega))) else (if h : i < 755401 then (if h : i < 752409 then checkRangeFast_sound m5i_node_chk_470 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_471 (by omega) (by omega)) else (if h : i < 758393 then checkRangeFast_sound m5i_node_chk_472 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_473 (by omega) (by omega))))
            else
              (if h : i < 771755 then (if h : i < 765849 then (if h : i < 762857 then checkRangeFast_sound m5i_node_chk_474 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_475 (by omega) (by omega)) else (if h : i < 768841 then checkRangeFast_sound m5i_node_chk_476 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_477 (by omega) (by omega))) else (if h : i < 776297 then (if h : i < 773305 then checkRangeFast_sound m5i_node_chk_478 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_479 (by omega) (by omega)) else (if h : i < 779289 then checkRangeFast_sound m5i_node_chk_480 (by omega) (by omega) else checkRangeFast_sound m5i_node_chk_481 (by omega) (by omega))))

private theorem m5i_vext_all : ∀ i < 266139, (checkVExtAt m5i_Ns 96 m5i_vecs m5i_extTbl m5i_outPoolsI m5i_vExt) i = true := fun i hi =>
  if h : i < 125278 then
    if h : i < 56945 then
      if h : i < 28016 then
        if h : i < 14767 then
          if h : i < 7266 then
            if h : i < 3661 then
              (if h : i < 1947 then (if h : i < 618 then checkRangeFast_sound m5i_vext_chk_0 (by omega) (by omega) else (if h : i < 1357 then checkRangeFast_sound m5i_vext_chk_1 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_2 (by omega) (by omega))) else (if h : i < 2583 then checkRangeFast_sound m5i_vext_chk_3 (by omega) (by omega) else (if h : i < 3209 then checkRangeFast_sound m5i_vext_chk_4 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_5 (by omega) (by omega))))
            else
              (if h : i < 5446 then (if h : i < 4287 then checkRangeFast_sound m5i_vext_chk_6 (by omega) (by omega) else (if h : i < 4860 then checkRangeFast_sound m5i_vext_chk_7 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_8 (by omega) (by omega))) else (if h : i < 6124 then checkRangeFast_sound m5i_vext_chk_9 (by omega) (by omega) else (if h : i < 6643 then checkRangeFast_sound m5i_vext_chk_10 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_11 (by omega) (by omega))))
          else
            if h : i < 10862 then
              (if h : i < 9055 then (if h : i < 7952 then checkRangeFast_sound m5i_vext_chk_12 (by omega) (by omega) else (if h : i < 8480 then checkRangeFast_sound m5i_vext_chk_13 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_14 (by omega) (by omega))) else (if h : i < 9669 then checkRangeFast_sound m5i_vext_chk_15 (by omega) (by omega) else (if h : i < 10330 then checkRangeFast_sound m5i_vext_chk_16 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_17 (by omega) (by omega))))
            else
              (if h : i < 12904 then (if h : i < 11456 then checkRangeFast_sound m5i_vext_chk_18 (by omega) (by omega) else (if h : i < 12130 then checkRangeFast_sound m5i_vext_chk_19 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_20 (by omega) (by omega))) else (if h : i < 13453 then checkRangeFast_sound m5i_vext_chk_21 (by omega) (by omega) else (if h : i < 14122 then checkRangeFast_sound m5i_vext_chk_22 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_23 (by omega) (by omega))))
        else
          if h : i < 21618 then
            if h : i < 18208 then
              (if h : i < 16456 then (if h : i < 15446 then checkRangeFast_sound m5i_vext_chk_24 (by omega) (by omega) else (if h : i < 15902 then checkRangeFast_sound m5i_vext_chk_25 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_26 (by omega) (by omega))) else (if h : i < 16968 then checkRangeFast_sound m5i_vext_chk_27 (by omega) (by omega) else (if h : i < 17638 then checkRangeFast_sound m5i_vext_chk_28 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_29 (by omega) (by omega))))
            else
              (if h : i < 19743 then (if h : i < 18614 then checkRangeFast_sound m5i_vext_chk_30 (by omega) (by omega) else (if h : i < 19130 then checkRangeFast_sound m5i_vext_chk_31 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_32 (by omega) (by omega))) else (if h : i < 20398 then checkRangeFast_sound m5i_vext_chk_33 (by omega) (by omega) else (if h : i < 20970 then checkRangeFast_sound m5i_vext_chk_34 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_35 (by omega) (by omega))))
          else
            if h : i < 24886 then
              (if h : i < 23288 then (if h : i < 22239 then checkRangeFast_sound m5i_vext_chk_36 (by omega) (by omega) else (if h : i < 22841 then checkRangeFast_sound m5i_vext_chk_37 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_38 (by omega) (by omega))) else (if h : i < 23712 then checkRangeFast_sound m5i_vext_chk_39 (by omega) (by omega) else (if h : i < 24286 then checkRangeFast_sound m5i_vext_chk_40 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_41 (by omega) (by omega))))
            else
              (if h : i < 26546 then (if h : i < 25329 then checkRangeFast_sound m5i_vext_chk_42 (by omega) (by omega) else (if h : i < 25924 then checkRangeFast_sound m5i_vext_chk_43 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_44 (by omega) (by omega))) else (if h : i < 26980 then checkRangeFast_sound m5i_vext_chk_45 (by omega) (by omega) else (if h : i < 27523 then checkRangeFast_sound m5i_vext_chk_46 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_47 (by omega) (by omega))))
      else
        if h : i < 42712 then
          if h : i < 35906 then
            if h : i < 32305 then
              (if h : i < 29435 then (if h : i < 28547 then checkRangeFast_sound m5i_vext_chk_48 (by omega) (by omega) else (if h : i < 28924 then checkRangeFast_sound m5i_vext_chk_49 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_50 (by omega) (by omega))) else (if h : i < 30314 then checkRangeFast_sound m5i_vext_chk_51 (by omega) (by omega) else (if h : i < 31307 then checkRangeFast_sound m5i_vext_chk_52 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_53 (by omega) (by omega))))
            else
              (if h : i < 34394 then (if h : i < 33303 then checkRangeFast_sound m5i_vext_chk_54 (by omega) (by omega) else (if h : i < 33948 then checkRangeFast_sound m5i_vext_chk_55 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_56 (by omega) (by omega))) else (if h : i < 34805 then checkRangeFast_sound m5i_vext_chk_57 (by omega) (by omega) else (if h : i < 35457 then checkRangeFast_sound m5i_vext_chk_58 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_59 (by omega) (by omega))))
          else
            if h : i < 39252 then
              (if h : i < 37642 then (if h : i < 36533 then checkRangeFast_sound m5i_vext_chk_60 (by omega) (by omega) else (if h : i < 37027 then checkRangeFast_sound m5i_vext_chk_61 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_62 (by omega) (by omega))) else (if h : i < 38134 then checkRangeFast_sound m5i_vext_chk_63 (by omega) (by omega) else (if h : i < 38748 then checkRangeFast_sound m5i_vext_chk_64 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_65 (by omega) (by omega))))
            else
              (if h : i < 41006 then (if h : i < 39832 then checkRangeFast_sound m5i_vext_chk_66 (by omega) (by omega) else (if h : i < 40506 then checkRangeFast_sound m5i_vext_chk_67 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_68 (by omega) (by omega))) else (if h : i < 41474 then checkRangeFast_sound m5i_vext_chk_69 (by omega) (by omega) else (if h : i < 42154 then checkRangeFast_sound m5i_vext_chk_70 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_71 (by omega) (by omega))))
        else
          if h : i < 49455 then
            if h : i < 45941 then
              (if h : i < 44280 then (if h : i < 43157 then checkRangeFast_sound m5i_vext_chk_72 (by omega) (by omega) else (if h : i < 43620 then checkRangeFast_sound m5i_vext_chk_73 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_74 (by omega) (by omega))) else (if h : i < 45048 then checkRangeFast_sound m5i_vext_chk_75 (by omega) (by omega) else (if h : i < 45526 then checkRangeFast_sound m5i_vext_chk_76 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_77 (by omega) (by omega))))
            else
              (if h : i < 47812 then (if h : i < 46400 then checkRangeFast_sound m5i_vext_chk_78 (by omega) (by omega) else (if h : i < 47113 then checkRangeFast_sound m5i_vext_chk_79 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_80 (by omega) (by omega))) else (if h : i < 48394 then checkRangeFast_sound m5i_vext_chk_81 (by omega) (by omega) else (if h : i < 48917 then checkRangeFast_sound m5i_vext_chk_82 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_83 (by omega) (by omega))))
          else
            if h : i < 53142 then
              (if h : i < 51573 then (if h : i < 50180 then checkRangeFast_sound m5i_vext_chk_84 (by omega) (by omega) else (if h : i < 50943 then checkRangeFast_sound m5i_vext_chk_85 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_86 (by omega) (by omega))) else (if h : i < 52030 then checkRangeFast_sound m5i_vext_chk_87 (by omega) (by omega) else (if h : i < 52478 then checkRangeFast_sound m5i_vext_chk_88 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_89 (by omega) (by omega))))
            else
              (if h : i < 55014 then (if h : i < 53829 then checkRangeFast_sound m5i_vext_chk_90 (by omega) (by omega) else (if h : i < 54564 then checkRangeFast_sound m5i_vext_chk_91 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_92 (by omega) (by omega))) else (if h : i < 55502 then checkRangeFast_sound m5i_vext_chk_93 (by omega) (by omega) else (if h : i < 56242 then checkRangeFast_sound m5i_vext_chk_94 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_95 (by omega) (by omega))))
    else
      if h : i < 90837 then
        if h : i < 73808 then
          if h : i < 64818 then
            if h : i < 61003 then
              (if h : i < 58883 then (if h : i < 57644 then checkRangeFast_sound m5i_vext_chk_96 (by omega) (by omega) else (if h : i < 58334 then checkRangeFast_sound m5i_vext_chk_97 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_98 (by omega) (by omega))) else (if h : i < 59616 then checkRangeFast_sound m5i_vext_chk_99 (by omega) (by omega) else (if h : i < 60318 then checkRangeFast_sound m5i_vext_chk_100 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_101 (by omega) (by omega))))
            else
              (if h : i < 62836 then (if h : i < 61514 then checkRangeFast_sound m5i_vext_chk_102 (by omega) (by omega) else (if h : i < 62151 then checkRangeFast_sound m5i_vext_chk_103 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_104 (by omega) (by omega))) else (if h : i < 63533 then checkRangeFast_sound m5i_vext_chk_105 (by omega) (by omega) else (if h : i < 64183 then checkRangeFast_sound m5i_vext_chk_106 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_107 (by omega) (by omega))))
          else
            if h : i < 69345 then
              (if h : i < 67134 then (if h : i < 65668 then checkRangeFast_sound m5i_vext_chk_108 (by omega) (by omega) else (if h : i < 66342 then checkRangeFast_sound m5i_vext_chk_109 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_110 (by omega) (by omega))) else (if h : i < 67913 then checkRangeFast_sound m5i_vext_chk_111 (by omega) (by omega) else (if h : i < 68586 then checkRangeFast_sound m5i_vext_chk_112 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_113 (by omega) (by omega))))
            else
              (if h : i < 71496 then (if h : i < 70136 then checkRangeFast_sound m5i_vext_chk_114 (by omega) (by omega) else (if h : i < 70865 then checkRangeFast_sound m5i_vext_chk_115 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_116 (by omega) (by omega))) else (if h : i < 72284 then checkRangeFast_sound m5i_vext_chk_117 (by omega) (by omega) else (if h : i < 72995 then checkRangeFast_sound m5i_vext_chk_118 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_119 (by omega) (by omega))))
        else
          if h : i < 82816 then
            if h : i < 78999 then
              (if h : i < 76006 then (if h : i < 74463 then checkRangeFast_sound m5i_vext_chk_120 (by omega) (by omega) else (if h : i < 75149 then checkRangeFast_sound m5i_vext_chk_121 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_122 (by omega) (by omega))) else (if h : i < 77004 then checkRangeFast_sound m5i_vext_chk_123 (by omega) (by omega) else (if h : i < 78001 then checkRangeFast_sound m5i_vext_chk_124 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_125 (by omega) (by omega))))
            else
              (if h : i < 80894 then (if h : i < 79773 then checkRangeFast_sound m5i_vext_chk_126 (by omega) (by omega) else (if h : i < 80263 then checkRangeFast_sound m5i_vext_chk_127 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_128 (by omega) (by omega))) else (if h : i < 81539 then checkRangeFast_sound m5i_vext_chk_129 (by omega) (by omega) else (if h : i < 82163 then checkRangeFast_sound m5i_vext_chk_130 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_131 (by omega) (by omega))))
          else
            if h : i < 86830 then
              (if h : i < 84910 then (if h : i < 83498 then checkRangeFast_sound m5i_vext_chk_132 (by omega) (by omega) else (if h : i < 84196 then checkRangeFast_sound m5i_vext_chk_133 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_134 (by omega) (by omega))) else (if h : i < 85428 then checkRangeFast_sound m5i_vext_chk_135 (by omega) (by omega) else (if h : i < 86104 then checkRangeFast_sound m5i_vext_chk_136 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_137 (by omega) (by omega))))
            else
              (if h : i < 88754 then (if h : i < 87412 then checkRangeFast_sound m5i_vext_chk_138 (by omega) (by omega) else (if h : i < 88061 then checkRangeFast_sound m5i_vext_chk_139 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_140 (by omega) (by omega))) else (if h : i < 89394 then checkRangeFast_sound m5i_vext_chk_141 (by omega) (by omega) else (if h : i < 90121 then checkRangeFast_sound m5i_vext_chk_142 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_143 (by omega) (by omega))))
      else
        if h : i < 107830 then
          if h : i < 99178 then
            if h : i < 95068 then
              (if h : i < 93055 then (if h : i < 91657 then checkRangeFast_sound m5i_vext_chk_144 (by omega) (by omega) else (if h : i < 92343 then checkRangeFast_sound m5i_vext_chk_145 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_146 (by omega) (by omega))) else (if h : i < 93756 then checkRangeFast_sound m5i_vext_chk_147 (by omega) (by omega) else (if h : i < 94409 then checkRangeFast_sound m5i_vext_chk_148 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_149 (by omega) (by omega))))
            else
              (if h : i < 97142 then (if h : i < 95776 then checkRangeFast_sound m5i_vext_chk_150 (by omega) (by omega) else (if h : i < 96471 then checkRangeFast_sound m5i_vext_chk_151 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_152 (by omega) (by omega))) else (if h : i < 97852 then checkRangeFast_sound m5i_vext_chk_153 (by omega) (by omega) else (if h : i < 98529 then checkRangeFast_sound m5i_vext_chk_154 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_155 (by omega) (by omega))))
          else
            if h : i < 103372 then
              (if h : i < 101184 then (if h : i < 99787 then checkRangeFast_sound m5i_vext_chk_156 (by omega) (by omega) else (if h : i < 100503 then checkRangeFast_sound m5i_vext_chk_157 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_158 (by omega) (by omega))) else (if h : i < 101731 then checkRangeFast_sound m5i_vext_chk_159 (by omega) (by omega) else (if h : i < 102686 then checkRangeFast_sound m5i_vext_chk_160 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_161 (by omega) (by omega))))
            else
              (if h : i < 105580 then (if h : i < 104082 then checkRangeFast_sound m5i_vext_chk_162 (by omega) (by omega) else (if h : i < 104895 then checkRangeFast_sound m5i_vext_chk_163 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_164 (by omega) (by omega))) else (if h : i < 106382 then checkRangeFast_sound m5i_vext_chk_165 (by omega) (by omega) else (if h : i < 107150 then checkRangeFast_sound m5i_vext_chk_166 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_167 (by omega) (by omega))))
        else
          if h : i < 116781 then
            if h : i < 112679 then
              (if h : i < 110092 then (if h : i < 108613 then checkRangeFast_sound m5i_vext_chk_168 (by omega) (by omega) else (if h : i < 109316 then checkRangeFast_sound m5i_vext_chk_169 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_170 (by omega) (by omega))) else (if h : i < 110797 then checkRangeFast_sound m5i_vext_chk_171 (by omega) (by omega) else (if h : i < 111681 then checkRangeFast_sound m5i_vext_chk_172 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_173 (by omega) (by omega))))
            else
              (if h : i < 114988 then (if h : i < 113677 then checkRangeFast_sound m5i_vext_chk_174 (by omega) (by omega) else (if h : i < 114433 then checkRangeFast_sound m5i_vext_chk_175 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_176 (by omega) (by omega))) else (if h : i < 115615 then checkRangeFast_sound m5i_vext_chk_177 (by omega) (by omega) else (if h : i < 116196 then checkRangeFast_sound m5i_vext_chk_178 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_179 (by omega) (by omega))))
          else
            if h : i < 120578 then
              (if h : i < 118603 then (if h : i < 117384 then checkRangeFast_sound m5i_vext_chk_180 (by omega) (by omega) else (if h : i < 117925 then checkRangeFast_sound m5i_vext_chk_181 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_182 (by omega) (by omega))) else (if h : i < 119329 then checkRangeFast_sound m5i_vext_chk_183 (by omega) (by omega) else (if h : i < 119904 then checkRangeFast_sound m5i_vext_chk_184 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_185 (by omega) (by omega))))
            else
              (if h : i < 122667 then (if h : i < 121263 then checkRangeFast_sound m5i_vext_chk_186 (by omega) (by omega) else (if h : i < 121997 then checkRangeFast_sound m5i_vext_chk_187 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_188 (by omega) (by omega))) else (if h : i < 124186 then (if h : i < 123286 then checkRangeFast_sound m5i_vext_chk_189 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_190 (by omega) (by omega)) else (if h : i < 124764 then checkRangeFast_sound m5i_vext_chk_191 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_192 (by omega) (by omega))))
  else
    if h : i < 189657 then
      if h : i < 159155 then
        if h : i < 141629 then
          if h : i < 133271 then
            if h : i < 129269 then
              (if h : i < 127288 then (if h : i < 125917 then checkRangeFast_sound m5i_vext_chk_193 (by omega) (by omega) else (if h : i < 126605 then checkRangeFast_sound m5i_vext_chk_194 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_195 (by omega) (by omega))) else (if h : i < 127971 then checkRangeFast_sound m5i_vext_chk_196 (by omega) (by omega) else (if h : i < 128676 then checkRangeFast_sound m5i_vext_chk_197 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_198 (by omega) (by omega))))
            else
              (if h : i < 131300 then (if h : i < 129974 then checkRangeFast_sound m5i_vext_chk_199 (by omega) (by omega) else (if h : i < 130624 then checkRangeFast_sound m5i_vext_chk_200 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_201 (by omega) (by omega))) else (if h : i < 131915 then checkRangeFast_sound m5i_vext_chk_202 (by omega) (by omega) else (if h : i < 132602 then checkRangeFast_sound m5i_vext_chk_203 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_204 (by omega) (by omega))))
          else
            if h : i < 137430 then
              (if h : i < 135326 then (if h : i < 134023 then checkRangeFast_sound m5i_vext_chk_205 (by omega) (by omega) else (if h : i < 134704 then checkRangeFast_sound m5i_vext_chk_206 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_207 (by omega) (by omega))) else (if h : i < 136013 then checkRangeFast_sound m5i_vext_chk_208 (by omega) (by omega) else (if h : i < 136725 then checkRangeFast_sound m5i_vext_chk_209 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_210 (by omega) (by omega))))
            else
              (if h : i < 139625 then (if h : i < 138133 then checkRangeFast_sound m5i_vext_chk_211 (by omega) (by omega) else (if h : i < 138860 then checkRangeFast_sound m5i_vext_chk_212 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_213 (by omega) (by omega))) else (if h : i < 140323 then checkRangeFast_sound m5i_vext_chk_214 (by omega) (by omega) else (if h : i < 140987 then checkRangeFast_sound m5i_vext_chk_215 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_216 (by omega) (by omega))))
        else
          if h : i < 150345 then
            if h : i < 146221 then
              (if h : i < 144331 then (if h : i < 142613 then checkRangeFast_sound m5i_vext_chk_217 (by omega) (by omega) else (if h : i < 143611 then checkRangeFast_sound m5i_vext_chk_218 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_219 (by omega) (by omega))) else (if h : i < 144948 then checkRangeFast_sound m5i_vext_chk_220 (by omega) (by omega) else (if h : i < 145589 then checkRangeFast_sound m5i_vext_chk_221 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_222 (by omega) (by omega))))
            else
              (if h : i < 148035 then (if h : i < 146880 then checkRangeFast_sound m5i_vext_chk_223 (by omega) (by omega) else (if h : i < 147450 then checkRangeFast_sound m5i_vext_chk_224 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_225 (by omega) (by omega))) else (if h : i < 148685 then checkRangeFast_sound m5i_vext_chk_226 (by omega) (by omega) else (if h : i < 149683 then checkRangeFast_sound m5i_vext_chk_227 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_228 (by omega) (by omega))))
          else
            if h : i < 154857 then
              (if h : i < 152456 then (if h : i < 150984 then checkRangeFast_sound m5i_vext_chk_229 (by omega) (by omega) else (if h : i < 151718 then checkRangeFast_sound m5i_vext_chk_230 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_231 (by omega) (by omega))) else (if h : i < 153183 then checkRangeFast_sound m5i_vext_chk_232 (by omega) (by omega) else (if h : i < 153961 then checkRangeFast_sound m5i_vext_chk_233 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_234 (by omega) (by omega))))
            else
              (if h : i < 157083 then (if h : i < 155612 then checkRangeFast_sound m5i_vext_chk_235 (by omega) (by omega) else (if h : i < 156349 then checkRangeFast_sound m5i_vext_chk_236 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_237 (by omega) (by omega))) else (if h : i < 157812 then checkRangeFast_sound m5i_vext_chk_238 (by omega) (by omega) else (if h : i < 158439 then checkRangeFast_sound m5i_vext_chk_239 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_240 (by omega) (by omega))))
      else
        if h : i < 174590 then
          if h : i < 167246 then
            if h : i < 162979 then
              (if h : i < 161835 then (if h : i < 160114 then checkRangeFast_sound m5i_vext_chk_241 (by omega) (by omega) else (if h : i < 161112 then checkRangeFast_sound m5i_vext_chk_242 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_243 (by omega) (by omega))) else (if h : i < 162153 then checkRangeFast_sound m5i_vext_chk_244 (by omega) (by omega) else (if h : i < 162448 then checkRangeFast_sound m5i_vext_chk_245 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_246 (by omega) (by omega))))
            else
              (if h : i < 164640 then (if h : i < 163558 then checkRangeFast_sound m5i_vext_chk_247 (by omega) (by omega) else (if h : i < 164154 then checkRangeFast_sound m5i_vext_chk_248 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_249 (by omega) (by omega))) else (if h : i < 165250 then checkRangeFast_sound m5i_vext_chk_250 (by omega) (by omega) else (if h : i < 166248 then checkRangeFast_sound m5i_vext_chk_251 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_252 (by omega) (by omega))))
          else
            if h : i < 170831 then
              (if h : i < 168868 then (if h : i < 167685 then checkRangeFast_sound m5i_vext_chk_253 (by omega) (by omega) else (if h : i < 168261 then checkRangeFast_sound m5i_vext_chk_254 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_255 (by omega) (by omega))) else (if h : i < 169543 then checkRangeFast_sound m5i_vext_chk_256 (by omega) (by omega) else (if h : i < 170286 then checkRangeFast_sound m5i_vext_chk_257 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_258 (by omega) (by omega))))
            else
              (if h : i < 173158 then (if h : i < 171452 then checkRangeFast_sound m5i_vext_chk_259 (by omega) (by omega) else (if h : i < 172450 then checkRangeFast_sound m5i_vext_chk_260 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_261 (by omega) (by omega))) else (if h : i < 173818 then checkRangeFast_sound m5i_vext_chk_262 (by omega) (by omega) else (if h : i < 174101 then checkRangeFast_sound m5i_vext_chk_263 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_264 (by omega) (by omega))))
        else
          if h : i < 181629 then
            if h : i < 177861 then
              (if h : i < 176481 then (if h : i < 175213 then checkRangeFast_sound m5i_vext_chk_265 (by omega) (by omega) else (if h : i < 175685 then checkRangeFast_sound m5i_vext_chk_266 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_267 (by omega) (by omega))) else (if h : i < 176811 then checkRangeFast_sound m5i_vext_chk_268 (by omega) (by omega) else (if h : i < 177284 then checkRangeFast_sound m5i_vext_chk_269 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_270 (by omega) (by omega))))
            else
              (if h : i < 179610 then (if h : i < 178553 then checkRangeFast_sound m5i_vext_chk_271 (by omega) (by omega) else (if h : i < 179115 then checkRangeFast_sound m5i_vext_chk_272 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_273 (by omega) (by omega))) else (if h : i < 180038 then checkRangeFast_sound m5i_vext_chk_274 (by omega) (by omega) else (if h : i < 181035 then checkRangeFast_sound m5i_vext_chk_275 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_276 (by omega) (by omega))))
          else
            if h : i < 185227 then
              (if h : i < 183163 then (if h : i < 181998 then checkRangeFast_sound m5i_vext_chk_277 (by omega) (by omega) else (if h : i < 182511 then checkRangeFast_sound m5i_vext_chk_278 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_279 (by omega) (by omega))) else (if h : i < 183871 then checkRangeFast_sound m5i_vext_chk_280 (by omega) (by omega) else (if h : i < 184468 then checkRangeFast_sound m5i_vext_chk_281 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_282 (by omega) (by omega))))
            else
              (if h : i < 187479 then (if h : i < 186224 then checkRangeFast_sound m5i_vext_chk_283 (by omega) (by omega) else (if h : i < 187041 then checkRangeFast_sound m5i_vext_chk_284 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_285 (by omega) (by omega))) else (if h : i < 188517 then (if h : i < 187954 then checkRangeFast_sound m5i_vext_chk_286 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_287 (by omega) (by omega)) else (if h : i < 189014 then checkRangeFast_sound m5i_vext_chk_288 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_289 (by omega) (by omega))))
    else
      if h : i < 225016 then
        if h : i < 205937 then
          if h : i < 197836 then
            if h : i < 193350 then
              (if h : i < 191144 then (if h : i < 190158 then checkRangeFast_sound m5i_vext_chk_290 (by omega) (by omega) else (if h : i < 190742 then checkRangeFast_sound m5i_vext_chk_291 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_292 (by omega) (by omega))) else (if h : i < 191639 then checkRangeFast_sound m5i_vext_chk_293 (by omega) (by omega) else (if h : i < 192353 then checkRangeFast_sound m5i_vext_chk_294 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_295 (by omega) (by omega))))
            else
              (if h : i < 195710 then (if h : i < 194347 then checkRangeFast_sound m5i_vext_chk_296 (by omega) (by omega) else (if h : i < 194985 then checkRangeFast_sound m5i_vext_chk_297 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_298 (by omega) (by omega))) else (if h : i < 196550 then checkRangeFast_sound m5i_vext_chk_299 (by omega) (by omega) else (if h : i < 197202 then checkRangeFast_sound m5i_vext_chk_300 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_301 (by omega) (by omega))))
          else
            if h : i < 201748 then
              (if h : i < 199862 then (if h : i < 198443 then checkRangeFast_sound m5i_vext_chk_302 (by omega) (by omega) else (if h : i < 199225 then checkRangeFast_sound m5i_vext_chk_303 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_304 (by omega) (by omega))) else (if h : i < 200528 then checkRangeFast_sound m5i_vext_chk_305 (by omega) (by omega) else (if h : i < 201212 then checkRangeFast_sound m5i_vext_chk_306 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_307 (by omega) (by omega))))
            else
              (if h : i < 203746 then (if h : i < 202391 then checkRangeFast_sound m5i_vext_chk_308 (by omega) (by omega) else (if h : i < 203078 then checkRangeFast_sound m5i_vext_chk_309 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_310 (by omega) (by omega))) else (if h : i < 204531 then checkRangeFast_sound m5i_vext_chk_311 (by omega) (by omega) else (if h : i < 205242 then checkRangeFast_sound m5i_vext_chk_312 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_313 (by omega) (by omega))))
        else
          if h : i < 215348 then
            if h : i < 210579 then
              (if h : i < 208490 then (if h : i < 206663 then checkRangeFast_sound m5i_vext_chk_314 (by omega) (by omega) else (if h : i < 207660 then checkRangeFast_sound m5i_vext_chk_315 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_316 (by omega) (by omega))) else (if h : i < 209122 then checkRangeFast_sound m5i_vext_chk_317 (by omega) (by omega) else (if h : i < 209829 then checkRangeFast_sound m5i_vext_chk_318 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_319 (by omega) (by omega))))
            else
              (if h : i < 212811 then (if h : i < 211284 then checkRangeFast_sound m5i_vext_chk_320 (by omega) (by omega) else (if h : i < 212091 then checkRangeFast_sound m5i_vext_chk_321 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_322 (by omega) (by omega))) else (if h : i < 213522 then checkRangeFast_sound m5i_vext_chk_323 (by omega) (by omega) else (if h : i < 214352 then checkRangeFast_sound m5i_vext_chk_324 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_325 (by omega) (by omega))))
          else
            if h : i < 220109 then
              (if h : i < 217983 then (if h : i < 216344 then checkRangeFast_sound m5i_vext_chk_326 (by omega) (by omega) else (if h : i < 217340 then checkRangeFast_sound m5i_vext_chk_327 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_328 (by omega) (by omega))) else (if h : i < 218687 then checkRangeFast_sound m5i_vext_chk_329 (by omega) (by omega) else (if h : i < 219389 then checkRangeFast_sound m5i_vext_chk_330 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_331 (by omega) (by omega))))
            else
              (if h : i < 222790 then (if h : i < 220822 then checkRangeFast_sound m5i_vext_chk_332 (by omega) (by omega) else (if h : i < 221794 then checkRangeFast_sound m5i_vext_chk_333 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_334 (by omega) (by omega))) else (if h : i < 223614 then checkRangeFast_sound m5i_vext_chk_335 (by omega) (by omega) else (if h : i < 224318 then checkRangeFast_sound m5i_vext_chk_336 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_337 (by omega) (by omega))))
      else
        if h : i < 243876 then
          if h : i < 234359 then
            if h : i < 229555 then
              (if h : i < 227059 then (if h : i < 225685 then checkRangeFast_sound m5i_vext_chk_338 (by omega) (by omega) else (if h : i < 226319 then checkRangeFast_sound m5i_vext_chk_339 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_340 (by omega) (by omega))) else (if h : i < 227784 then checkRangeFast_sound m5i_vext_chk_341 (by omega) (by omega) else (if h : i < 228742 then checkRangeFast_sound m5i_vext_chk_342 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_343 (by omega) (by omega))))
            else
              (if h : i < 231848 then (if h : i < 230303 then checkRangeFast_sound m5i_vext_chk_344 (by omega) (by omega) else (if h : i < 231128 then checkRangeFast_sound m5i_vext_chk_345 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_346 (by omega) (by omega))) else (if h : i < 232581 then checkRangeFast_sound m5i_vext_chk_347 (by omega) (by omega) else (if h : i < 233363 then checkRangeFast_sound m5i_vext_chk_348 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_349 (by omega) (by omega))))
          else
            if h : i < 239036 then
              (if h : i < 236818 then (if h : i < 235248 then checkRangeFast_sound m5i_vext_chk_350 (by omega) (by omega) else (if h : i < 236036 then checkRangeFast_sound m5i_vext_chk_351 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_352 (by omega) (by omega))) else (if h : i < 237511 then checkRangeFast_sound m5i_vext_chk_353 (by omega) (by omega) else (if h : i < 238100 then checkRangeFast_sound m5i_vext_chk_354 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_355 (by omega) (by omega))))
            else
              (if h : i < 241446 then (if h : i < 239772 then checkRangeFast_sound m5i_vext_chk_356 (by omega) (by omega) else (if h : i < 240506 then checkRangeFast_sound m5i_vext_chk_357 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_358 (by omega) (by omega))) else (if h : i < 242263 then checkRangeFast_sound m5i_vext_chk_359 (by omega) (by omega) else (if h : i < 243189 then checkRangeFast_sound m5i_vext_chk_360 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_361 (by omega) (by omega))))
        else
          if h : i < 254169 then
            if h : i < 249124 then
              (if h : i < 246615 then (if h : i < 244804 then checkRangeFast_sound m5i_vext_chk_362 (by omega) (by omega) else (if h : i < 245619 then checkRangeFast_sound m5i_vext_chk_363 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_364 (by omega) (by omega))) else (if h : i < 247440 then checkRangeFast_sound m5i_vext_chk_365 (by omega) (by omega) else (if h : i < 248182 then checkRangeFast_sound m5i_vext_chk_366 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_367 (by omega) (by omega))))
            else
              (if h : i < 251606 then (if h : i < 250029 then checkRangeFast_sound m5i_vext_chk_368 (by omega) (by omega) else (if h : i < 250798 then checkRangeFast_sound m5i_vext_chk_369 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_370 (by omega) (by omega))) else (if h : i < 252461 then checkRangeFast_sound m5i_vext_chk_371 (by omega) (by omega) else (if h : i < 253336 then checkRangeFast_sound m5i_vext_chk_372 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_373 (by omega) (by omega))))
          else
            if h : i < 259549 then
              (if h : i < 256781 then (if h : i < 255114 then checkRangeFast_sound m5i_vext_chk_374 (by omega) (by omega) else (if h : i < 255881 then checkRangeFast_sound m5i_vext_chk_375 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_376 (by omega) (by omega))) else (if h : i < 257679 then checkRangeFast_sound m5i_vext_chk_377 (by omega) (by omega) else (if h : i < 258609 then checkRangeFast_sound m5i_vext_chk_378 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_379 (by omega) (by omega))))
            else
              (if h : i < 262463 then (if h : i < 260544 then checkRangeFast_sound m5i_vext_chk_380 (by omega) (by omega) else (if h : i < 261533 then checkRangeFast_sound m5i_vext_chk_381 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_382 (by omega) (by omega))) else (if h : i < 264394 then (if h : i < 263457 then checkRangeFast_sound m5i_vext_chk_383 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_384 (by omega) (by omega)) else (if h : i < 265283 then checkRangeFast_sound m5i_vext_chk_385 (by omega) (by omega) else checkRangeFast_sound m5i_vext_chk_386 (by omega) (by omega))))

private theorem m5i_eo6_all : ∀ i < 11955, (m5i_checkExtO6At) i = true := fun i hi =>
  if h : i < 7610 then
    if h : i < 3916 then
      if h : i < 1960 then
        if h : i < 1010 then
          if h : i < 518 then
            if h : i < 247 then
              (if h : i < 88 then (if h : i < 41 then checkRangeFast_sound m5i_eo6_chk_0 (by omega) (by omega) else (if h : i < 78 then checkRangeFast_sound m5i_eo6_chk_1 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_2 (by omega) (by omega))) else (if h : i < 176 then (if h : i < 151 then checkRangeFast_sound m5i_eo6_chk_3 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_4 (by omega) (by omega)) else (if h : i < 212 then checkRangeFast_sound m5i_eo6_chk_5 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_6 (by omega) (by omega))))
            else
              (if h : i < 380 then (if h : i < 316 then (if h : i < 281 then checkRangeFast_sound m5i_eo6_chk_7 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_8 (by omega) (by omega)) else (if h : i < 347 then checkRangeFast_sound m5i_eo6_chk_9 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_10 (by omega) (by omega))) else (if h : i < 444 then (if h : i < 416 then checkRangeFast_sound m5i_eo6_chk_11 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_12 (by omega) (by omega)) else (if h : i < 482 then checkRangeFast_sound m5i_eo6_chk_13 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_14 (by omega) (by omega))))
          else
            if h : i < 753 then
              (if h : i < 634 then (if h : i < 557 then checkRangeFast_sound m5i_eo6_chk_15 (by omega) (by omega) else (if h : i < 605 then checkRangeFast_sound m5i_eo6_chk_16 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_17 (by omega) (by omega))) else (if h : i < 681 then (if h : i < 654 then checkRangeFast_sound m5i_eo6_chk_18 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_19 (by omega) (by omega)) else (if h : i < 715 then checkRangeFast_sound m5i_eo6_chk_20 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_21 (by omega) (by omega))))
            else
              (if h : i < 854 then (if h : i < 804 then (if h : i < 772 then checkRangeFast_sound m5i_eo6_chk_22 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_23 (by omega) (by omega)) else (if h : i < 838 then checkRangeFast_sound m5i_eo6_chk_24 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_25 (by omega) (by omega))) else (if h : i < 939 then (if h : i < 911 then checkRangeFast_sound m5i_eo6_chk_26 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_27 (by omega) (by omega)) else (if h : i < 972 then checkRangeFast_sound m5i_eo6_chk_28 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_29 (by omega) (by omega))))
        else
          if h : i < 1487 then
            if h : i < 1239 then
              (if h : i < 1106 then (if h : i < 1036 then checkRangeFast_sound m5i_eo6_chk_30 (by omega) (by omega) else (if h : i < 1072 then checkRangeFast_sound m5i_eo6_chk_31 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_32 (by omega) (by omega))) else (if h : i < 1180 then (if h : i < 1141 then checkRangeFast_sound m5i_eo6_chk_33 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_34 (by omega) (by omega)) else (if h : i < 1201 then checkRangeFast_sound m5i_eo6_chk_35 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_36 (by omega) (by omega))))
            else
              (if h : i < 1353 then (if h : i < 1298 then (if h : i < 1277 then checkRangeFast_sound m5i_eo6_chk_37 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_38 (by omega) (by omega)) else (if h : i < 1322 then checkRangeFast_sound m5i_eo6_chk_39 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_40 (by omega) (by omega))) else (if h : i < 1410 then (if h : i < 1375 then checkRangeFast_sound m5i_eo6_chk_41 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_42 (by omega) (by omega)) else (if h : i < 1449 then checkRangeFast_sound m5i_eo6_chk_43 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_44 (by omega) (by omega))))
          else
            if h : i < 1732 then
              (if h : i < 1585 then (if h : i < 1525 then checkRangeFast_sound m5i_eo6_chk_45 (by omega) (by omega) else (if h : i < 1558 then checkRangeFast_sound m5i_eo6_chk_46 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_47 (by omega) (by omega))) else (if h : i < 1663 then (if h : i < 1625 then checkRangeFast_sound m5i_eo6_chk_48 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_49 (by omega) (by omega)) else (if h : i < 1699 then checkRangeFast_sound m5i_eo6_chk_50 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_51 (by omega) (by omega))))
            else
              (if h : i < 1834 then (if h : i < 1788 then (if h : i < 1764 then checkRangeFast_sound m5i_eo6_chk_52 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_53 (by omega) (by omega)) else (if h : i < 1801 then checkRangeFast_sound m5i_eo6_chk_54 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_55 (by omega) (by omega))) else (if h : i < 1907 then (if h : i < 1870 then checkRangeFast_sound m5i_eo6_chk_56 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_57 (by omega) (by omega)) else (if h : i < 1938 then checkRangeFast_sound m5i_eo6_chk_58 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_59 (by omega) (by omega))))
      else
        if h : i < 2888 then
          if h : i < 2429 then
            if h : i < 2196 then
              (if h : i < 2059 then (if h : i < 1998 then checkRangeFast_sound m5i_eo6_chk_60 (by omega) (by omega) else (if h : i < 2037 then checkRangeFast_sound m5i_eo6_chk_61 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_62 (by omega) (by omega))) else (if h : i < 2128 then (if h : i < 2097 then checkRangeFast_sound m5i_eo6_chk_63 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_64 (by omega) (by omega)) else (if h : i < 2165 then checkRangeFast_sound m5i_eo6_chk_65 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_66 (by omega) (by omega))))
            else
              (if h : i < 2309 then (if h : i < 2265 then (if h : i < 2225 then checkRangeFast_sound m5i_eo6_chk_67 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_68 (by omega) (by omega)) else (if h : i < 2293 then checkRangeFast_sound m5i_eo6_chk_69 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_70 (by omega) (by omega))) else (if h : i < 2380 then (if h : i < 2348 then checkRangeFast_sound m5i_eo6_chk_71 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_72 (by omega) (by omega)) else (if h : i < 2401 then checkRangeFast_sound m5i_eo6_chk_73 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_74 (by omega) (by omega))))
          else
            if h : i < 2651 then
              (if h : i < 2537 then (if h : i < 2465 then checkRangeFast_sound m5i_eo6_chk_75 (by omega) (by omega) else (if h : i < 2501 then checkRangeFast_sound m5i_eo6_chk_76 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_77 (by omega) (by omega))) else (if h : i < 2602 then (if h : i < 2564 then checkRangeFast_sound m5i_eo6_chk_78 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_79 (by omega) (by omega)) else (if h : i < 2631 then checkRangeFast_sound m5i_eo6_chk_80 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_81 (by omega) (by omega))))
            else
              (if h : i < 2754 then (if h : i < 2710 then (if h : i < 2677 then checkRangeFast_sound m5i_eo6_chk_82 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_83 (by omega) (by omega)) else (if h : i < 2726 then checkRangeFast_sound m5i_eo6_chk_84 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_85 (by omega) (by omega))) else (if h : i < 2811 then (if h : i < 2772 then checkRangeFast_sound m5i_eo6_chk_86 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_87 (by omega) (by omega)) else (if h : i < 2850 then checkRangeFast_sound m5i_eo6_chk_88 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_89 (by omega) (by omega))))
        else
          if h : i < 3381 then
            if h : i < 3101 then
              (if h : i < 2975 then (if h : i < 2909 then checkRangeFast_sound m5i_eo6_chk_90 (by omega) (by omega) else (if h : i < 2933 then checkRangeFast_sound m5i_eo6_chk_91 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_92 (by omega) (by omega))) else (if h : i < 3039 then (if h : i < 3013 then checkRangeFast_sound m5i_eo6_chk_93 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_94 (by omega) (by omega)) else (if h : i < 3072 then checkRangeFast_sound m5i_eo6_chk_95 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_96 (by omega) (by omega))))
            else
              (if h : i < 3234 then (if h : i < 3175 then (if h : i < 3136 then checkRangeFast_sound m5i_eo6_chk_97 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_98 (by omega) (by omega)) else (if h : i < 3205 then checkRangeFast_sound m5i_eo6_chk_99 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_100 (by omega) (by omega))) else (if h : i < 3305 then (if h : i < 3265 then checkRangeFast_sound m5i_eo6_chk_101 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_102 (by omega) (by omega)) else (if h : i < 3343 then checkRangeFast_sound m5i_eo6_chk_103 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_104 (by omega) (by omega))))
          else
            if h : i < 3645 then
              (if h : i < 3501 then (if h : i < 3448 then (if h : i < 3414 then checkRangeFast_sound m5i_eo6_chk_105 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_106 (by omega) (by omega)) else (if h : i < 3467 then checkRangeFast_sound m5i_eo6_chk_107 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_108 (by omega) (by omega))) else (if h : i < 3572 then (if h : i < 3534 then checkRangeFast_sound m5i_eo6_chk_109 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_110 (by omega) (by omega)) else (if h : i < 3605 then checkRangeFast_sound m5i_eo6_chk_111 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_112 (by omega) (by omega))))
            else
              (if h : i < 3785 then (if h : i < 3720 then (if h : i < 3681 then checkRangeFast_sound m5i_eo6_chk_113 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_114 (by omega) (by omega)) else (if h : i < 3759 then checkRangeFast_sound m5i_eo6_chk_115 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_116 (by omega) (by omega))) else (if h : i < 3858 then (if h : i < 3824 then checkRangeFast_sound m5i_eo6_chk_117 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_118 (by omega) (by omega)) else (if h : i < 3898 then checkRangeFast_sound m5i_eo6_chk_119 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_120 (by omega) (by omega))))
    else
      if h : i < 5826 then
        if h : i < 4885 then
          if h : i < 4402 then
            if h : i < 4132 then
              (if h : i < 3993 then (if h : i < 3945 then checkRangeFast_sound m5i_eo6_chk_121 (by omega) (by omega) else (if h : i < 3974 then checkRangeFast_sound m5i_eo6_chk_122 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_123 (by omega) (by omega))) else (if h : i < 4068 then (if h : i < 4033 then checkRangeFast_sound m5i_eo6_chk_124 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_125 (by omega) (by omega)) else (if h : i < 4092 then checkRangeFast_sound m5i_eo6_chk_126 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_127 (by omega) (by omega))))
            else
              (if h : i < 4280 then (if h : i < 4204 then (if h : i < 4169 then checkRangeFast_sound m5i_eo6_chk_128 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_129 (by omega) (by omega)) else (if h : i < 4243 then checkRangeFast_sound m5i_eo6_chk_130 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_131 (by omega) (by omega))) else (if h : i < 4326 then (if h : i < 4300 then checkRangeFast_sound m5i_eo6_chk_132 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_133 (by omega) (by omega)) else (if h : i < 4364 then checkRangeFast_sound m5i_eo6_chk_134 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_135 (by omega) (by omega))))
          else
            if h : i < 4632 then
              (if h : i < 4500 then (if h : i < 4436 then checkRangeFast_sound m5i_eo6_chk_136 (by omega) (by omega) else (if h : i < 4466 then checkRangeFast_sound m5i_eo6_chk_137 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_138 (by omega) (by omega))) else (if h : i < 4561 then (if h : i < 4535 then checkRangeFast_sound m5i_eo6_chk_139 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_140 (by omega) (by omega)) else (if h : i < 4596 then checkRangeFast_sound m5i_eo6_chk_141 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_142 (by omega) (by omega))))
            else
              (if h : i < 4765 then (if h : i < 4694 then (if h : i < 4665 then checkRangeFast_sound m5i_eo6_chk_143 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_144 (by omega) (by omega)) else (if h : i < 4734 then checkRangeFast_sound m5i_eo6_chk_145 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_146 (by omega) (by omega))) else (if h : i < 4817 then (if h : i < 4785 then checkRangeFast_sound m5i_eo6_chk_147 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_148 (by omega) (by omega)) else (if h : i < 4845 then checkRangeFast_sound m5i_eo6_chk_149 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_150 (by omega) (by omega))))
        else
          if h : i < 5354 then
            if h : i < 5104 then
              (if h : i < 4975 then (if h : i < 4911 then checkRangeFast_sound m5i_eo6_chk_151 (by omega) (by omega) else (if h : i < 4941 then checkRangeFast_sound m5i_eo6_chk_152 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_153 (by omega) (by omega))) else (if h : i < 5041 then (if h : i < 5004 then checkRangeFast_sound m5i_eo6_chk_154 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_155 (by omega) (by omega)) else (if h : i < 5071 then checkRangeFast_sound m5i_eo6_chk_156 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_157 (by omega) (by omega))))
            else
              (if h : i < 5211 then (if h : i < 5149 then (if h : i < 5123 then checkRangeFast_sound m5i_eo6_chk_158 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_159 (by omega) (by omega)) else (if h : i < 5185 then checkRangeFast_sound m5i_eo6_chk_160 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_161 (by omega) (by omega))) else (if h : i < 5284 then (if h : i < 5244 then checkRangeFast_sound m5i_eo6_chk_162 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_163 (by omega) (by omega)) else (if h : i < 5323 then checkRangeFast_sound m5i_eo6_chk_164 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_165 (by omega) (by omega))))
          else
            if h : i < 5571 then
              (if h : i < 5451 then (if h : i < 5385 then checkRangeFast_sound m5i_eo6_chk_166 (by omega) (by omega) else (if h : i < 5416 then checkRangeFast_sound m5i_eo6_chk_167 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_168 (by omega) (by omega))) else (if h : i < 5519 then (if h : i < 5482 then checkRangeFast_sound m5i_eo6_chk_169 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_170 (by omega) (by omega)) else (if h : i < 5544 then checkRangeFast_sound m5i_eo6_chk_171 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_172 (by omega) (by omega))))
            else
              (if h : i < 5686 then (if h : i < 5621 then (if h : i < 5598 then checkRangeFast_sound m5i_eo6_chk_173 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_174 (by omega) (by omega)) else (if h : i < 5649 then checkRangeFast_sound m5i_eo6_chk_175 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_176 (by omega) (by omega))) else (if h : i < 5759 then (if h : i < 5721 then checkRangeFast_sound m5i_eo6_chk_177 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_178 (by omega) (by omega)) else (if h : i < 5796 then checkRangeFast_sound m5i_eo6_chk_179 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_180 (by omega) (by omega))))
      else
        if h : i < 6785 then
          if h : i < 6333 then
            if h : i < 6051 then
              (if h : i < 5912 then (if h : i < 5866 then checkRangeFast_sound m5i_eo6_chk_181 (by omega) (by omega) else (if h : i < 5883 then checkRangeFast_sound m5i_eo6_chk_182 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_183 (by omega) (by omega))) else (if h : i < 5979 then (if h : i < 5945 then checkRangeFast_sound m5i_eo6_chk_184 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_185 (by omega) (by omega)) else (if h : i < 6017 then checkRangeFast_sound m5i_eo6_chk_186 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_187 (by omega) (by omega))))
            else
              (if h : i < 6200 then (if h : i < 6126 then (if h : i < 6087 then checkRangeFast_sound m5i_eo6_chk_188 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_189 (by omega) (by omega)) else (if h : i < 6162 then checkRangeFast_sound m5i_eo6_chk_190 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_191 (by omega) (by omega))) else (if h : i < 6266 then (if h : i < 6232 then checkRangeFast_sound m5i_eo6_chk_192 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_193 (by omega) (by omega)) else (if h : i < 6296 then checkRangeFast_sound m5i_eo6_chk_194 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_195 (by omega) (by omega))))
          else
            if h : i < 6530 then
              (if h : i < 6424 then (if h : i < 6358 then checkRangeFast_sound m5i_eo6_chk_196 (by omega) (by omega) else (if h : i < 6396 then checkRangeFast_sound m5i_eo6_chk_197 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_198 (by omega) (by omega))) else (if h : i < 6478 then (if h : i < 6449 then checkRangeFast_sound m5i_eo6_chk_199 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_200 (by omega) (by omega)) else (if h : i < 6498 then checkRangeFast_sound m5i_eo6_chk_201 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_202 (by omega) (by omega))))
            else
              (if h : i < 6662 then (if h : i < 6593 then (if h : i < 6560 then checkRangeFast_sound m5i_eo6_chk_203 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_204 (by omega) (by omega)) else (if h : i < 6627 then checkRangeFast_sound m5i_eo6_chk_205 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_206 (by omega) (by omega))) else (if h : i < 6712 then (if h : i < 6692 then checkRangeFast_sound m5i_eo6_chk_207 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_208 (by omega) (by omega)) else (if h : i < 6751 then checkRangeFast_sound m5i_eo6_chk_209 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_210 (by omega) (by omega))))
        else
          if h : i < 7274 then
            if h : i < 7011 then
              (if h : i < 6870 then (if h : i < 6809 then checkRangeFast_sound m5i_eo6_chk_211 (by omega) (by omega) else (if h : i < 6838 then checkRangeFast_sound m5i_eo6_chk_212 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_213 (by omega) (by omega))) else (if h : i < 6935 then (if h : i < 6897 then checkRangeFast_sound m5i_eo6_chk_214 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_215 (by omega) (by omega)) else (if h : i < 6973 then checkRangeFast_sound m5i_eo6_chk_216 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_217 (by omega) (by omega))))
            else
              (if h : i < 7134 then (if h : i < 7071 then (if h : i < 7040 then checkRangeFast_sound m5i_eo6_chk_218 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_219 (by omega) (by omega)) else (if h : i < 7107 then checkRangeFast_sound m5i_eo6_chk_220 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_221 (by omega) (by omega))) else (if h : i < 7196 then (if h : i < 7161 then checkRangeFast_sound m5i_eo6_chk_222 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_223 (by omega) (by omega)) else (if h : i < 7235 then checkRangeFast_sound m5i_eo6_chk_224 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_225 (by omega) (by omega))))
          else
            if h : i < 7444 then
              (if h : i < 7377 then (if h : i < 7340 then (if h : i < 7303 then checkRangeFast_sound m5i_eo6_chk_226 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_227 (by omega) (by omega)) else (if h : i < 7353 then checkRangeFast_sound m5i_eo6_chk_228 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_229 (by omega) (by omega))) else (if h : i < 7403 then (if h : i < 7392 then checkRangeFast_sound m5i_eo6_chk_230 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_231 (by omega) (by omega)) else (if h : i < 7431 then checkRangeFast_sound m5i_eo6_chk_232 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_233 (by omega) (by omega))))
            else
              (if h : i < 7545 then (if h : i < 7496 then (if h : i < 7477 then checkRangeFast_sound m5i_eo6_chk_234 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_235 (by omega) (by omega)) else (if h : i < 7520 then checkRangeFast_sound m5i_eo6_chk_236 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_237 (by omega) (by omega))) else (if h : i < 7580 then (if h : i < 7561 then checkRangeFast_sound m5i_eo6_chk_238 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_239 (by omega) (by omega)) else (if h : i < 7590 then checkRangeFast_sound m5i_eo6_chk_240 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_241 (by omega) (by omega))))
  else
    if h : i < 9990 then
      if h : i < 8759 then
        if h : i < 8100 then
          if h : i < 7860 then
            if h : i < 7756 then
              (if h : i < 7684 then (if h : i < 7636 then checkRangeFast_sound m5i_eo6_chk_242 (by omega) (by omega) else (if h : i < 7659 then checkRangeFast_sound m5i_eo6_chk_243 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_244 (by omega) (by omega))) else (if h : i < 7729 then (if h : i < 7706 then checkRangeFast_sound m5i_eo6_chk_245 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_246 (by omega) (by omega)) else (if h : i < 7747 then checkRangeFast_sound m5i_eo6_chk_247 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_248 (by omega) (by omega))))
            else
              (if h : i < 7814 then (if h : i < 7778 then (if h : i < 7770 then checkRangeFast_sound m5i_eo6_chk_249 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_250 (by omega) (by omega)) else (if h : i < 7796 then checkRangeFast_sound m5i_eo6_chk_251 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_252 (by omega) (by omega))) else (if h : i < 7831 then (if h : i < 7823 then checkRangeFast_sound m5i_eo6_chk_253 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_254 (by omega) (by omega)) else (if h : i < 7847 then checkRangeFast_sound m5i_eo6_chk_255 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_256 (by omega) (by omega))))
          else
            if h : i < 7957 then
              (if h : i < 7897 then (if h : i < 7871 then checkRangeFast_sound m5i_eo6_chk_257 (by omega) (by omega) else (if h : i < 7879 then checkRangeFast_sound m5i_eo6_chk_258 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_259 (by omega) (by omega))) else (if h : i < 7924 then (if h : i < 7915 then checkRangeFast_sound m5i_eo6_chk_260 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_261 (by omega) (by omega)) else (if h : i < 7946 then checkRangeFast_sound m5i_eo6_chk_262 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_263 (by omega) (by omega))))
            else
              (if h : i < 8015 then (if h : i < 7990 then (if h : i < 7975 then checkRangeFast_sound m5i_eo6_chk_264 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_265 (by omega) (by omega)) else (if h : i < 8001 then checkRangeFast_sound m5i_eo6_chk_266 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_267 (by omega) (by omega))) else (if h : i < 8052 then (if h : i < 8023 then checkRangeFast_sound m5i_eo6_chk_268 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_269 (by omega) (by omega)) else (if h : i < 8080 then checkRangeFast_sound m5i_eo6_chk_270 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_271 (by omega) (by omega))))
        else
          if h : i < 8426 then
            if h : i < 8257 then
              (if h : i < 8167 then (if h : i < 8120 then checkRangeFast_sound m5i_eo6_chk_272 (by omega) (by omega) else (if h : i < 8151 then checkRangeFast_sound m5i_eo6_chk_273 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_274 (by omega) (by omega))) else (if h : i < 8209 then (if h : i < 8191 then checkRangeFast_sound m5i_eo6_chk_275 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_276 (by omega) (by omega)) else (if h : i < 8231 then checkRangeFast_sound m5i_eo6_chk_277 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_278 (by omega) (by omega))))
            else
              (if h : i < 8343 then (if h : i < 8300 then (if h : i < 8276 then checkRangeFast_sound m5i_eo6_chk_279 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_280 (by omega) (by omega)) else (if h : i < 8320 then checkRangeFast_sound m5i_eo6_chk_281 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_282 (by omega) (by omega))) else (if h : i < 8375 then (if h : i < 8358 then checkRangeFast_sound m5i_eo6_chk_283 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_284 (by omega) (by omega)) else (if h : i < 8410 then checkRangeFast_sound m5i_eo6_chk_285 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_286 (by omega) (by omega))))
          else
            if h : i < 8579 then
              (if h : i < 8485 then (if h : i < 8439 then checkRangeFast_sound m5i_eo6_chk_287 (by omega) (by omega) else (if h : i < 8471 then checkRangeFast_sound m5i_eo6_chk_288 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_289 (by omega) (by omega))) else (if h : i < 8538 then (if h : i < 8521 then checkRangeFast_sound m5i_eo6_chk_290 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_291 (by omega) (by omega)) else (if h : i < 8550 then checkRangeFast_sound m5i_eo6_chk_292 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_293 (by omega) (by omega))))
            else
              (if h : i < 8659 then (if h : i < 8611 then (if h : i < 8597 then checkRangeFast_sound m5i_eo6_chk_294 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_295 (by omega) (by omega)) else (if h : i < 8637 then checkRangeFast_sound m5i_eo6_chk_296 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_297 (by omega) (by omega))) else (if h : i < 8712 then (if h : i < 8674 then checkRangeFast_sound m5i_eo6_chk_298 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_299 (by omega) (by omega)) else (if h : i < 8746 then checkRangeFast_sound m5i_eo6_chk_300 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_301 (by omega) (by omega))))
      else
        if h : i < 9338 then
          if h : i < 9124 then
            if h : i < 8926 then
              (if h : i < 8849 then (if h : i < 8793 then checkRangeFast_sound m5i_eo6_chk_302 (by omega) (by omega) else (if h : i < 8830 then checkRangeFast_sound m5i_eo6_chk_303 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_304 (by omega) (by omega))) else (if h : i < 8889 then (if h : i < 8864 then checkRangeFast_sound m5i_eo6_chk_305 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_306 (by omega) (by omega)) else (if h : i < 8901 then checkRangeFast_sound m5i_eo6_chk_307 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_308 (by omega) (by omega))))
            else
              (if h : i < 9032 then (if h : i < 8976 then (if h : i < 8937 then checkRangeFast_sound m5i_eo6_chk_309 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_310 (by omega) (by omega)) else (if h : i < 9002 then checkRangeFast_sound m5i_eo6_chk_311 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_312 (by omega) (by omega))) else (if h : i < 9074 then (if h : i < 9054 then checkRangeFast_sound m5i_eo6_chk_313 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_314 (by omega) (by omega)) else (if h : i < 9103 then checkRangeFast_sound m5i_eo6_chk_315 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_316 (by omega) (by omega))))
          else
            if h : i < 9236 then
              (if h : i < 9168 then (if h : i < 9141 then checkRangeFast_sound m5i_eo6_chk_317 (by omega) (by omega) else (if h : i < 9151 then checkRangeFast_sound m5i_eo6_chk_318 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_319 (by omega) (by omega))) else (if h : i < 9186 then (if h : i < 9179 then checkRangeFast_sound m5i_eo6_chk_320 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_321 (by omega) (by omega)) else (if h : i < 9218 then checkRangeFast_sound m5i_eo6_chk_322 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_323 (by omega) (by omega))))
            else
              (if h : i < 9283 then (if h : i < 9254 then (if h : i < 9246 then checkRangeFast_sound m5i_eo6_chk_324 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_325 (by omega) (by omega)) else (if h : i < 9270 then checkRangeFast_sound m5i_eo6_chk_326 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_327 (by omega) (by omega))) else (if h : i < 9312 then (if h : i < 9293 then checkRangeFast_sound m5i_eo6_chk_328 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_329 (by omega) (by omega)) else (if h : i < 9322 then checkRangeFast_sound m5i_eo6_chk_330 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_331 (by omega) (by omega))))
        else
          if h : i < 9602 then
            if h : i < 9454 then
              (if h : i < 9384 then (if h : i < 9352 then checkRangeFast_sound m5i_eo6_chk_332 (by omega) (by omega) else (if h : i < 9367 then checkRangeFast_sound m5i_eo6_chk_333 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_334 (by omega) (by omega))) else (if h : i < 9421 then (if h : i < 9393 then checkRangeFast_sound m5i_eo6_chk_335 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_336 (by omega) (by omega)) else (if h : i < 9433 then checkRangeFast_sound m5i_eo6_chk_337 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_338 (by omega) (by omega))))
            else
              (if h : i < 9519 then (if h : i < 9488 then (if h : i < 9469 then checkRangeFast_sound m5i_eo6_chk_339 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_340 (by omega) (by omega)) else (if h : i < 9500 then checkRangeFast_sound m5i_eo6_chk_341 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_342 (by omega) (by omega))) else (if h : i < 9537 then (if h : i < 9531 then checkRangeFast_sound m5i_eo6_chk_343 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_344 (by omega) (by omega)) else (if h : i < 9572 then checkRangeFast_sound m5i_eo6_chk_345 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_346 (by omega) (by omega))))
          else
            if h : i < 9796 then
              (if h : i < 9707 then (if h : i < 9648 then (if h : i < 9629 then checkRangeFast_sound m5i_eo6_chk_347 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_348 (by omega) (by omega)) else (if h : i < 9669 then checkRangeFast_sound m5i_eo6_chk_349 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_350 (by omega) (by omega))) else (if h : i < 9746 then (if h : i < 9727 then checkRangeFast_sound m5i_eo6_chk_351 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_352 (by omega) (by omega)) else (if h : i < 9771 then checkRangeFast_sound m5i_eo6_chk_353 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_354 (by omega) (by omega))))
            else
              (if h : i < 9888 then (if h : i < 9838 then (if h : i < 9817 then checkRangeFast_sound m5i_eo6_chk_355 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_356 (by omega) (by omega)) else (if h : i < 9869 then checkRangeFast_sound m5i_eo6_chk_357 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_358 (by omega) (by omega))) else (if h : i < 9941 then (if h : i < 9914 then checkRangeFast_sound m5i_eo6_chk_359 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_360 (by omega) (by omega)) else (if h : i < 9969 then checkRangeFast_sound m5i_eo6_chk_361 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_362 (by omega) (by omega))))
    else
      if h : i < 11071 then
        if h : i < 10516 then
          if h : i < 10294 then
            if h : i < 10137 then
              (if h : i < 10044 then (if h : i < 10007 then checkRangeFast_sound m5i_eo6_chk_363 (by omega) (by omega) else (if h : i < 10023 then checkRangeFast_sound m5i_eo6_chk_364 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_365 (by omega) (by omega))) else (if h : i < 10100 then (if h : i < 10076 then checkRangeFast_sound m5i_eo6_chk_366 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_367 (by omega) (by omega)) else (if h : i < 10120 then checkRangeFast_sound m5i_eo6_chk_368 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_369 (by omega) (by omega))))
            else
              (if h : i < 10228 then (if h : i < 10196 then (if h : i < 10175 then checkRangeFast_sound m5i_eo6_chk_370 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_371 (by omega) (by omega)) else (if h : i < 10206 then checkRangeFast_sound m5i_eo6_chk_372 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_373 (by omega) (by omega))) else (if h : i < 10256 then (if h : i < 10243 then checkRangeFast_sound m5i_eo6_chk_374 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_375 (by omega) (by omega)) else (if h : i < 10273 then checkRangeFast_sound m5i_eo6_chk_376 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_377 (by omega) (by omega))))
          else
            if h : i < 10421 then
              (if h : i < 10347 then (if h : i < 10313 then checkRangeFast_sound m5i_eo6_chk_378 (by omega) (by omega) else (if h : i < 10333 then checkRangeFast_sound m5i_eo6_chk_379 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_380 (by omega) (by omega))) else (if h : i < 10383 then (if h : i < 10361 then checkRangeFast_sound m5i_eo6_chk_381 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_382 (by omega) (by omega)) else (if h : i < 10401 then checkRangeFast_sound m5i_eo6_chk_383 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_384 (by omega) (by omega))))
            else
              (if h : i < 10469 then (if h : i < 10444 then (if h : i < 10434 then checkRangeFast_sound m5i_eo6_chk_385 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_386 (by omega) (by omega)) else (if h : i < 10457 then checkRangeFast_sound m5i_eo6_chk_387 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_388 (by omega) (by omega))) else (if h : i < 10491 then (if h : i < 10480 then checkRangeFast_sound m5i_eo6_chk_389 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_390 (by omega) (by omega)) else (if h : i < 10503 then checkRangeFast_sound m5i_eo6_chk_391 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_392 (by omega) (by omega))))
        else
          if h : i < 10769 then
            if h : i < 10619 then
              (if h : i < 10556 then (if h : i < 10530 then checkRangeFast_sound m5i_eo6_chk_393 (by omega) (by omega) else (if h : i < 10543 then checkRangeFast_sound m5i_eo6_chk_394 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_395 (by omega) (by omega))) else (if h : i < 10577 then (if h : i < 10567 then checkRangeFast_sound m5i_eo6_chk_396 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_397 (by omega) (by omega)) else (if h : i < 10603 then checkRangeFast_sound m5i_eo6_chk_398 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_399 (by omega) (by omega))))
            else
              (if h : i < 10695 then (if h : i < 10660 then (if h : i < 10641 then checkRangeFast_sound m5i_eo6_chk_400 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_401 (by omega) (by omega)) else (if h : i < 10677 then checkRangeFast_sound m5i_eo6_chk_402 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_403 (by omega) (by omega))) else (if h : i < 10731 then (if h : i < 10715 then checkRangeFast_sound m5i_eo6_chk_404 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_405 (by omega) (by omega)) else (if h : i < 10745 then checkRangeFast_sound m5i_eo6_chk_406 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_407 (by omega) (by omega))))
          else
            if h : i < 10902 then
              (if h : i < 10833 then (if h : i < 10790 then checkRangeFast_sound m5i_eo6_chk_408 (by omega) (by omega) else (if h : i < 10801 then checkRangeFast_sound m5i_eo6_chk_409 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_410 (by omega) (by omega))) else (if h : i < 10871 then (if h : i < 10844 then checkRangeFast_sound m5i_eo6_chk_411 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_412 (by omega) (by omega)) else (if h : i < 10884 then checkRangeFast_sound m5i_eo6_chk_413 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_414 (by omega) (by omega))))
            else
              (if h : i < 10985 then (if h : i < 10947 then (if h : i < 10920 then checkRangeFast_sound m5i_eo6_chk_415 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_416 (by omega) (by omega)) else (if h : i < 10974 then checkRangeFast_sound m5i_eo6_chk_417 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_418 (by omega) (by omega))) else (if h : i < 11039 then (if h : i < 11011 then checkRangeFast_sound m5i_eo6_chk_419 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_420 (by omega) (by omega)) else (if h : i < 11052 then checkRangeFast_sound m5i_eo6_chk_421 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_422 (by omega) (by omega))))
      else
        if h : i < 11509 then
          if h : i < 11326 then
            if h : i < 11222 then
              (if h : i < 11140 then (if h : i < 11091 then checkRangeFast_sound m5i_eo6_chk_423 (by omega) (by omega) else (if h : i < 11117 then checkRangeFast_sound m5i_eo6_chk_424 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_425 (by omega) (by omega))) else (if h : i < 11186 then (if h : i < 11161 then checkRangeFast_sound m5i_eo6_chk_426 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_427 (by omega) (by omega)) else (if h : i < 11205 then checkRangeFast_sound m5i_eo6_chk_428 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_429 (by omega) (by omega))))
            else
              (if h : i < 11267 then (if h : i < 11249 then (if h : i < 11238 then checkRangeFast_sound m5i_eo6_chk_430 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_431 (by omega) (by omega)) else (if h : i < 11259 then checkRangeFast_sound m5i_eo6_chk_432 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_433 (by omega) (by omega))) else (if h : i < 11304 then (if h : i < 11291 then checkRangeFast_sound m5i_eo6_chk_434 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_435 (by omega) (by omega)) else (if h : i < 11312 then checkRangeFast_sound m5i_eo6_chk_436 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_437 (by omega) (by omega))))
          else
            if h : i < 11404 then
              (if h : i < 11356 then (if h : i < 11334 then checkRangeFast_sound m5i_eo6_chk_438 (by omega) (by omega) else (if h : i < 11348 then checkRangeFast_sound m5i_eo6_chk_439 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_440 (by omega) (by omega))) else (if h : i < 11381 then (if h : i < 11371 then checkRangeFast_sound m5i_eo6_chk_441 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_442 (by omega) (by omega)) else (if h : i < 11396 then checkRangeFast_sound m5i_eo6_chk_443 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_444 (by omega) (by omega))))
            else
              (if h : i < 11457 then (if h : i < 11431 then (if h : i < 11423 then checkRangeFast_sound m5i_eo6_chk_445 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_446 (by omega) (by omega)) else (if h : i < 11447 then checkRangeFast_sound m5i_eo6_chk_447 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_448 (by omega) (by omega))) else (if h : i < 11485 then (if h : i < 11473 then checkRangeFast_sound m5i_eo6_chk_449 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_450 (by omega) (by omega)) else (if h : i < 11495 then checkRangeFast_sound m5i_eo6_chk_451 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_452 (by omega) (by omega))))
        else
          if h : i < 11778 then
            if h : i < 11648 then
              (if h : i < 11572 then (if h : i < 11538 then checkRangeFast_sound m5i_eo6_chk_453 (by omega) (by omega) else (if h : i < 11556 then checkRangeFast_sound m5i_eo6_chk_454 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_455 (by omega) (by omega))) else (if h : i < 11616 then (if h : i < 11588 then checkRangeFast_sound m5i_eo6_chk_456 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_457 (by omega) (by omega)) else (if h : i < 11629 then checkRangeFast_sound m5i_eo6_chk_458 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_459 (by omega) (by omega))))
            else
              (if h : i < 11708 then (if h : i < 11680 then (if h : i < 11663 then checkRangeFast_sound m5i_eo6_chk_460 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_461 (by omega) (by omega)) else (if h : i < 11694 then checkRangeFast_sound m5i_eo6_chk_462 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_463 (by omega) (by omega))) else (if h : i < 11743 then (if h : i < 11730 then checkRangeFast_sound m5i_eo6_chk_464 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_465 (by omega) (by omega)) else (if h : i < 11763 then checkRangeFast_sound m5i_eo6_chk_466 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_467 (by omega) (by omega))))
          else
            if h : i < 11893 then
              (if h : i < 11833 then (if h : i < 11810 then (if h : i < 11792 then checkRangeFast_sound m5i_eo6_chk_468 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_469 (by omega) (by omega)) else (if h : i < 11821 then checkRangeFast_sound m5i_eo6_chk_470 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_471 (by omega) (by omega))) else (if h : i < 11869 then (if h : i < 11848 then checkRangeFast_sound m5i_eo6_chk_472 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_473 (by omega) (by omega)) else (if h : i < 11883 then checkRangeFast_sound m5i_eo6_chk_474 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_475 (by omega) (by omega))))
            else
              (if h : i < 11942 then (if h : i < 11921 then (if h : i < 11901 then checkRangeFast_sound m5i_eo6_chk_476 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_477 (by omega) (by omega)) else (if h : i < 11933 then checkRangeFast_sound m5i_eo6_chk_478 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_479 (by omega) (by omega))) else (if h : i < 11950 then (if h : i < 11946 then checkRangeFast_sound m5i_eo6_chk_480 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_481 (by omega) (by omega)) else (if h : i < 11954 then checkRangeFast_sound m5i_eo6_chk_482 (by omega) (by omega) else checkRangeFast_sound m5i_eo6_chk_483 (by omega) (by omega))))

private theorem m5i_br_all_0 : ∀ i < 14691, (m5i_checkBrAt) i = true := fun i hi =>
      if h : i < 7280 then
        if h : i < 3654 then
          if h : i < 1816 then
            if h : i < 899 then
              if h : i < 481 then
                if h : i < 223 then
                  if h : i < 111 then
                    (if h : i < 44 then (if h : i < 26 then checkRangeFast_sound m5i_br_chk_0 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1 (by omega) (by omega)) else (if h : i < 66 then checkRangeFast_sound m5i_br_chk_2 (by omega) (by omega) else (if h : i < 89 then checkRangeFast_sound m5i_br_chk_3 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_4 (by omega) (by omega))))
                  else
                    (if h : i < 154 then (if h : i < 124 then checkRangeFast_sound m5i_br_chk_5 (by omega) (by omega) else (if h : i < 140 then checkRangeFast_sound m5i_br_chk_6 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_7 (by omega) (by omega))) else (if h : i < 176 then checkRangeFast_sound m5i_br_chk_8 (by omega) (by omega) else (if h : i < 199 then checkRangeFast_sound m5i_br_chk_9 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_10 (by omega) (by omega))))
                else
                  if h : i < 353 then
                    (if h : i < 290 then (if h : i < 243 then checkRangeFast_sound m5i_br_chk_11 (by omega) (by omega) else (if h : i < 266 then checkRangeFast_sound m5i_br_chk_12 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_13 (by omega) (by omega))) else (if h : i < 307 then checkRangeFast_sound m5i_br_chk_14 (by omega) (by omega) else (if h : i < 334 then checkRangeFast_sound m5i_br_chk_15 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_16 (by omega) (by omega))))
                  else
                    (if h : i < 414 then (if h : i < 375 then checkRangeFast_sound m5i_br_chk_17 (by omega) (by omega) else (if h : i < 392 then checkRangeFast_sound m5i_br_chk_18 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_19 (by omega) (by omega))) else (if h : i < 436 then checkRangeFast_sound m5i_br_chk_20 (by omega) (by omega) else (if h : i < 457 then checkRangeFast_sound m5i_br_chk_21 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_22 (by omega) (by omega))))
              else
                if h : i < 717 then
                  if h : i < 602 then
                    (if h : i < 536 then (if h : i < 496 then checkRangeFast_sound m5i_br_chk_23 (by omega) (by omega) else (if h : i < 513 then checkRangeFast_sound m5i_br_chk_24 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_25 (by omega) (by omega))) else (if h : i < 558 then checkRangeFast_sound m5i_br_chk_26 (by omega) (by omega) else (if h : i < 581 then checkRangeFast_sound m5i_br_chk_27 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_28 (by omega) (by omega))))
                  else
                    (if h : i < 657 then (if h : i < 625 then checkRangeFast_sound m5i_br_chk_29 (by omega) (by omega) else (if h : i < 638 then checkRangeFast_sound m5i_br_chk_30 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_31 (by omega) (by omega))) else (if h : i < 675 then checkRangeFast_sound m5i_br_chk_32 (by omega) (by omega) else (if h : i < 697 then checkRangeFast_sound m5i_br_chk_33 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_34 (by omega) (by omega))))
                else
                  if h : i < 806 then
                    (if h : i < 761 then (if h : i < 729 then checkRangeFast_sound m5i_br_chk_35 (by omega) (by omega) else (if h : i < 745 then checkRangeFast_sound m5i_br_chk_36 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_37 (by omega) (by omega))) else (if h : i < 776 then checkRangeFast_sound m5i_br_chk_38 (by omega) (by omega) else (if h : i < 790 then checkRangeFast_sound m5i_br_chk_39 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_40 (by omega) (by omega))))
                  else
                    (if h : i < 850 then (if h : i < 822 then checkRangeFast_sound m5i_br_chk_41 (by omega) (by omega) else (if h : i < 834 then checkRangeFast_sound m5i_br_chk_42 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_43 (by omega) (by omega))) else (if h : i < 871 then checkRangeFast_sound m5i_br_chk_44 (by omega) (by omega) else (if h : i < 884 then checkRangeFast_sound m5i_br_chk_45 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_46 (by omega) (by omega))))
            else
              if h : i < 1357 then
                if h : i < 1129 then
                  if h : i < 992 then
                    (if h : i < 941 then (if h : i < 915 then checkRangeFast_sound m5i_br_chk_47 (by omega) (by omega) else (if h : i < 925 then checkRangeFast_sound m5i_br_chk_48 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_49 (by omega) (by omega))) else (if h : i < 956 then checkRangeFast_sound m5i_br_chk_50 (by omega) (by omega) else (if h : i < 979 then checkRangeFast_sound m5i_br_chk_51 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_52 (by omega) (by omega))))
                  else
                    (if h : i < 1061 then (if h : i < 1014 then checkRangeFast_sound m5i_br_chk_53 (by omega) (by omega) else (if h : i < 1037 then checkRangeFast_sound m5i_br_chk_54 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_55 (by omega) (by omega))) else (if h : i < 1089 then checkRangeFast_sound m5i_br_chk_56 (by omega) (by omega) else (if h : i < 1105 then checkRangeFast_sound m5i_br_chk_57 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_58 (by omega) (by omega))))
                else
                  if h : i < 1232 then
                    (if h : i < 1183 then (if h : i < 1150 then checkRangeFast_sound m5i_br_chk_59 (by omega) (by omega) else (if h : i < 1169 then checkRangeFast_sound m5i_br_chk_60 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_61 (by omega) (by omega))) else (if h : i < 1200 then checkRangeFast_sound m5i_br_chk_62 (by omega) (by omega) else (if h : i < 1216 then checkRangeFast_sound m5i_br_chk_63 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_64 (by omega) (by omega))))
                  else
                    (if h : i < 1291 then (if h : i < 1250 then checkRangeFast_sound m5i_br_chk_65 (by omega) (by omega) else (if h : i < 1274 then checkRangeFast_sound m5i_br_chk_66 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_67 (by omega) (by omega))) else (if h : i < 1312 then checkRangeFast_sound m5i_br_chk_68 (by omega) (by omega) else (if h : i < 1334 then checkRangeFast_sound m5i_br_chk_69 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_70 (by omega) (by omega))))
              else
                if h : i < 1564 then
                  if h : i < 1470 then
                    (if h : i < 1419 then (if h : i < 1374 then checkRangeFast_sound m5i_br_chk_71 (by omega) (by omega) else (if h : i < 1396 then checkRangeFast_sound m5i_br_chk_72 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_73 (by omega) (by omega))) else (if h : i < 1440 then checkRangeFast_sound m5i_br_chk_74 (by omega) (by omega) else (if h : i < 1454 then checkRangeFast_sound m5i_br_chk_75 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_76 (by omega) (by omega))))
                  else
                    (if h : i < 1523 then (if h : i < 1493 then checkRangeFast_sound m5i_br_chk_77 (by omega) (by omega) else (if h : i < 1508 then checkRangeFast_sound m5i_br_chk_78 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_79 (by omega) (by omega))) else (if h : i < 1536 then checkRangeFast_sound m5i_br_chk_80 (by omega) (by omega) else (if h : i < 1549 then checkRangeFast_sound m5i_br_chk_81 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_82 (by omega) (by omega))))
                else
                  if h : i < 1691 then
                    (if h : i < 1610 then (if h : i < 1574 then checkRangeFast_sound m5i_br_chk_83 (by omega) (by omega) else (if h : i < 1593 then checkRangeFast_sound m5i_br_chk_84 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_85 (by omega) (by omega))) else (if h : i < 1643 then checkRangeFast_sound m5i_br_chk_86 (by omega) (by omega) else (if h : i < 1667 then checkRangeFast_sound m5i_br_chk_87 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_88 (by omega) (by omega))))
                  else
                    (if h : i < 1748 then (if h : i < 1708 then checkRangeFast_sound m5i_br_chk_89 (by omega) (by omega) else (if h : i < 1728 then checkRangeFast_sound m5i_br_chk_90 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_91 (by omega) (by omega))) else (if h : i < 1772 then checkRangeFast_sound m5i_br_chk_92 (by omega) (by omega) else (if h : i < 1795 then checkRangeFast_sound m5i_br_chk_93 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_94 (by omega) (by omega))))
          else
            if h : i < 2709 then
              if h : i < 2295 then
                if h : i < 2056 then
                  if h : i < 1927 then
                    (if h : i < 1862 then (if h : i < 1840 then checkRangeFast_sound m5i_br_chk_95 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_96 (by omega) (by omega)) else (if h : i < 1886 then checkRangeFast_sound m5i_br_chk_97 (by omega) (by omega) else (if h : i < 1910 then checkRangeFast_sound m5i_br_chk_98 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_99 (by omega) (by omega))))
                  else
                    (if h : i < 1995 then (if h : i < 1954 then checkRangeFast_sound m5i_br_chk_100 (by omega) (by omega) else (if h : i < 1973 then checkRangeFast_sound m5i_br_chk_101 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_102 (by omega) (by omega))) else (if h : i < 2012 then checkRangeFast_sound m5i_br_chk_103 (by omega) (by omega) else (if h : i < 2034 then checkRangeFast_sound m5i_br_chk_104 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_105 (by omega) (by omega))))
                else
                  if h : i < 2178 then
                    (if h : i < 2116 then (if h : i < 2077 then checkRangeFast_sound m5i_br_chk_106 (by omega) (by omega) else (if h : i < 2101 then checkRangeFast_sound m5i_br_chk_107 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_108 (by omega) (by omega))) else (if h : i < 2133 then checkRangeFast_sound m5i_br_chk_109 (by omega) (by omega) else (if h : i < 2156 then checkRangeFast_sound m5i_br_chk_110 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_111 (by omega) (by omega))))
                  else
                    (if h : i < 2245 then (if h : i < 2201 then checkRangeFast_sound m5i_br_chk_112 (by omega) (by omega) else (if h : i < 2222 then checkRangeFast_sound m5i_br_chk_113 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_114 (by omega) (by omega))) else (if h : i < 2258 then checkRangeFast_sound m5i_br_chk_115 (by omega) (by omega) else (if h : i < 2277 then checkRangeFast_sound m5i_br_chk_116 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_117 (by omega) (by omega))))
              else
                if h : i < 2491 then
                  if h : i < 2396 then
                    (if h : i < 2349 then (if h : i < 2317 then checkRangeFast_sound m5i_br_chk_118 (by omega) (by omega) else (if h : i < 2337 then checkRangeFast_sound m5i_br_chk_119 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_120 (by omega) (by omega))) else (if h : i < 2365 then checkRangeFast_sound m5i_br_chk_121 (by omega) (by omega) else (if h : i < 2381 then checkRangeFast_sound m5i_br_chk_122 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_123 (by omega) (by omega))))
                  else
                    (if h : i < 2442 then (if h : i < 2410 then checkRangeFast_sound m5i_br_chk_124 (by omega) (by omega) else (if h : i < 2426 then checkRangeFast_sound m5i_br_chk_125 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_126 (by omega) (by omega))) else (if h : i < 2454 then checkRangeFast_sound m5i_br_chk_127 (by omega) (by omega) else (if h : i < 2470 then checkRangeFast_sound m5i_br_chk_128 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_129 (by omega) (by omega))))
                else
                  if h : i < 2576 then
                    (if h : i < 2535 then (if h : i < 2504 then checkRangeFast_sound m5i_br_chk_130 (by omega) (by omega) else (if h : i < 2519 then checkRangeFast_sound m5i_br_chk_131 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_132 (by omega) (by omega))) else (if h : i < 2545 then checkRangeFast_sound m5i_br_chk_133 (by omega) (by omega) else (if h : i < 2561 then checkRangeFast_sound m5i_br_chk_134 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_135 (by omega) (by omega))))
                  else
                    (if h : i < 2634 then (if h : i < 2599 then checkRangeFast_sound m5i_br_chk_136 (by omega) (by omega) else (if h : i < 2612 then checkRangeFast_sound m5i_br_chk_137 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_138 (by omega) (by omega))) else (if h : i < 2657 then checkRangeFast_sound m5i_br_chk_139 (by omega) (by omega) else (if h : i < 2681 then checkRangeFast_sound m5i_br_chk_140 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_141 (by omega) (by omega))))
            else
              if h : i < 3156 then
                if h : i < 2932 then
                  if h : i < 2820 then
                    (if h : i < 2770 then (if h : i < 2725 then checkRangeFast_sound m5i_br_chk_142 (by omega) (by omega) else (if h : i < 2749 then checkRangeFast_sound m5i_br_chk_143 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_144 (by omega) (by omega))) else (if h : i < 2789 then checkRangeFast_sound m5i_br_chk_145 (by omega) (by omega) else (if h : i < 2803 then checkRangeFast_sound m5i_br_chk_146 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_147 (by omega) (by omega))))
                  else
                    (if h : i < 2870 then (if h : i < 2836 then checkRangeFast_sound m5i_br_chk_148 (by omega) (by omega) else (if h : i < 2852 then checkRangeFast_sound m5i_br_chk_149 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_150 (by omega) (by omega))) else (if h : i < 2894 then checkRangeFast_sound m5i_br_chk_151 (by omega) (by omega) else (if h : i < 2911 then checkRangeFast_sound m5i_br_chk_152 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_153 (by omega) (by omega))))
                else
                  if h : i < 3060 then
                    (if h : i < 2994 then (if h : i < 2954 then checkRangeFast_sound m5i_br_chk_154 (by omega) (by omega) else (if h : i < 2977 then checkRangeFast_sound m5i_br_chk_155 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_156 (by omega) (by omega))) else (if h : i < 3016 then checkRangeFast_sound m5i_br_chk_157 (by omega) (by omega) else (if h : i < 3039 then checkRangeFast_sound m5i_br_chk_158 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_159 (by omega) (by omega))))
                  else
                    (if h : i < 3113 then (if h : i < 3074 then checkRangeFast_sound m5i_br_chk_160 (by omega) (by omega) else (if h : i < 3090 then checkRangeFast_sound m5i_br_chk_161 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_162 (by omega) (by omega))) else (if h : i < 3128 then checkRangeFast_sound m5i_br_chk_163 (by omega) (by omega) else (if h : i < 3143 then checkRangeFast_sound m5i_br_chk_164 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_165 (by omega) (by omega))))
              else
                if h : i < 3392 then
                  if h : i < 3263 then
                    (if h : i < 3194 then (if h : i < 3169 then checkRangeFast_sound m5i_br_chk_166 (by omega) (by omega) else (if h : i < 3184 then checkRangeFast_sound m5i_br_chk_167 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_168 (by omega) (by omega))) else (if h : i < 3213 then checkRangeFast_sound m5i_br_chk_169 (by omega) (by omega) else (if h : i < 3230 then checkRangeFast_sound m5i_br_chk_170 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_171 (by omega) (by omega))))
                  else
                    (if h : i < 3328 then (if h : i < 3287 then checkRangeFast_sound m5i_br_chk_172 (by omega) (by omega) else (if h : i < 3311 then checkRangeFast_sound m5i_br_chk_173 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_174 (by omega) (by omega))) else (if h : i < 3348 then checkRangeFast_sound m5i_br_chk_175 (by omega) (by omega) else (if h : i < 3368 then checkRangeFast_sound m5i_br_chk_176 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_177 (by omega) (by omega))))
                else
                  if h : i < 3530 then
                    (if h : i < 3460 then (if h : i < 3415 then checkRangeFast_sound m5i_br_chk_178 (by omega) (by omega) else (if h : i < 3436 then checkRangeFast_sound m5i_br_chk_179 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_180 (by omega) (by omega))) else (if h : i < 3482 then checkRangeFast_sound m5i_br_chk_181 (by omega) (by omega) else (if h : i < 3506 then checkRangeFast_sound m5i_br_chk_182 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_183 (by omega) (by omega))))
                  else
                    (if h : i < 3593 then (if h : i < 3547 then checkRangeFast_sound m5i_br_chk_184 (by omega) (by omega) else (if h : i < 3574 then checkRangeFast_sound m5i_br_chk_185 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_186 (by omega) (by omega))) else (if h : i < 3615 then checkRangeFast_sound m5i_br_chk_187 (by omega) (by omega) else (if h : i < 3632 then checkRangeFast_sound m5i_br_chk_188 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_189 (by omega) (by omega))))
        else
          if h : i < 5485 then
            if h : i < 4514 then
              if h : i < 4074 then
                if h : i < 3878 then
                  if h : i < 3753 then
                    (if h : i < 3697 then (if h : i < 3676 then checkRangeFast_sound m5i_br_chk_190 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_191 (by omega) (by omega)) else (if h : i < 3721 then checkRangeFast_sound m5i_br_chk_192 (by omega) (by omega) else (if h : i < 3736 then checkRangeFast_sound m5i_br_chk_193 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_194 (by omega) (by omega))))
                  else
                    (if h : i < 3821 then (if h : i < 3776 then checkRangeFast_sound m5i_br_chk_195 (by omega) (by omega) else (if h : i < 3798 then checkRangeFast_sound m5i_br_chk_196 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_197 (by omega) (by omega))) else (if h : i < 3842 then checkRangeFast_sound m5i_br_chk_198 (by omega) (by omega) else (if h : i < 3865 then checkRangeFast_sound m5i_br_chk_199 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_200 (by omega) (by omega))))
                else
                  if h : i < 3985 then
                    (if h : i < 3937 then (if h : i < 3897 then checkRangeFast_sound m5i_br_chk_201 (by omega) (by omega) else (if h : i < 3915 then checkRangeFast_sound m5i_br_chk_202 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_203 (by omega) (by omega))) else (if h : i < 3957 then checkRangeFast_sound m5i_br_chk_204 (by omega) (by omega) else (if h : i < 3969 then checkRangeFast_sound m5i_br_chk_205 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_206 (by omega) (by omega))))
                  else
                    (if h : i < 4030 then (if h : i < 4001 then checkRangeFast_sound m5i_br_chk_207 (by omega) (by omega) else (if h : i < 4016 then checkRangeFast_sound m5i_br_chk_208 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_209 (by omega) (by omega))) else (if h : i < 4046 then checkRangeFast_sound m5i_br_chk_210 (by omega) (by omega) else (if h : i < 4062 then checkRangeFast_sound m5i_br_chk_211 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_212 (by omega) (by omega))))
              else
                if h : i < 4277 then
                  if h : i < 4165 then
                    (if h : i < 4124 then (if h : i < 4090 then checkRangeFast_sound m5i_br_chk_213 (by omega) (by omega) else (if h : i < 4111 then checkRangeFast_sound m5i_br_chk_214 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_215 (by omega) (by omega))) else (if h : i < 4139 then checkRangeFast_sound m5i_br_chk_216 (by omega) (by omega) else (if h : i < 4155 then checkRangeFast_sound m5i_br_chk_217 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_218 (by omega) (by omega))))
                  else
                    (if h : i < 4219 then (if h : i < 4181 then checkRangeFast_sound m5i_br_chk_219 (by omega) (by omega) else (if h : i < 4196 then checkRangeFast_sound m5i_br_chk_220 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_221 (by omega) (by omega))) else (if h : i < 4232 then checkRangeFast_sound m5i_br_chk_222 (by omega) (by omega) else (if h : i < 4254 then checkRangeFast_sound m5i_br_chk_223 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_224 (by omega) (by omega))))
                else
                  if h : i < 4409 then
                    (if h : i < 4345 then (if h : i < 4301 then checkRangeFast_sound m5i_br_chk_225 (by omega) (by omega) else (if h : i < 4329 then checkRangeFast_sound m5i_br_chk_226 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_227 (by omega) (by omega))) else (if h : i < 4369 then checkRangeFast_sound m5i_br_chk_228 (by omega) (by omega) else (if h : i < 4390 then checkRangeFast_sound m5i_br_chk_229 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_230 (by omega) (by omega))))
                  else
                    (if h : i < 4456 then (if h : i < 4423 then checkRangeFast_sound m5i_br_chk_231 (by omega) (by omega) else (if h : i < 4440 then checkRangeFast_sound m5i_br_chk_232 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_233 (by omega) (by omega))) else (if h : i < 4472 then checkRangeFast_sound m5i_br_chk_234 (by omega) (by omega) else (if h : i < 4490 then checkRangeFast_sound m5i_br_chk_235 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_236 (by omega) (by omega))))
            else
              if h : i < 4968 then
                if h : i < 4748 then
                  if h : i < 4636 then
                    (if h : i < 4574 then (if h : i < 4531 then checkRangeFast_sound m5i_br_chk_237 (by omega) (by omega) else (if h : i < 4552 then checkRangeFast_sound m5i_br_chk_238 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_239 (by omega) (by omega))) else (if h : i < 4597 then checkRangeFast_sound m5i_br_chk_240 (by omega) (by omega) else (if h : i < 4614 then checkRangeFast_sound m5i_br_chk_241 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_242 (by omega) (by omega))))
                  else
                    (if h : i < 4694 then (if h : i < 4659 then checkRangeFast_sound m5i_br_chk_243 (by omega) (by omega) else (if h : i < 4680 then checkRangeFast_sound m5i_br_chk_244 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_245 (by omega) (by omega))) else (if h : i < 4710 then checkRangeFast_sound m5i_br_chk_246 (by omega) (by omega) else (if h : i < 4733 then checkRangeFast_sound m5i_br_chk_247 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_248 (by omega) (by omega))))
                else
                  if h : i < 4833 then
                    (if h : i < 4789 then (if h : i < 4763 then checkRangeFast_sound m5i_br_chk_249 (by omega) (by omega) else (if h : i < 4776 then checkRangeFast_sound m5i_br_chk_250 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_251 (by omega) (by omega))) else (if h : i < 4804 then checkRangeFast_sound m5i_br_chk_252 (by omega) (by omega) else (if h : i < 4814 then checkRangeFast_sound m5i_br_chk_253 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_254 (by omega) (by omega))))
                  else
                    (if h : i < 4907 then (if h : i < 4850 then checkRangeFast_sound m5i_br_chk_255 (by omega) (by omega) else (if h : i < 4883 then checkRangeFast_sound m5i_br_chk_256 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_257 (by omega) (by omega))) else (if h : i < 4931 then checkRangeFast_sound m5i_br_chk_258 (by omega) (by omega) else (if h : i < 4948 then checkRangeFast_sound m5i_br_chk_259 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_260 (by omega) (by omega))))
              else
                if h : i < 5235 then
                  if h : i < 5102 then
                    (if h : i < 5035 then (if h : i < 4988 then checkRangeFast_sound m5i_br_chk_261 (by omega) (by omega) else (if h : i < 5012 then checkRangeFast_sound m5i_br_chk_262 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_263 (by omega) (by omega))) else (if h : i < 5056 then checkRangeFast_sound m5i_br_chk_264 (by omega) (by omega) else (if h : i < 5080 then checkRangeFast_sound m5i_br_chk_265 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_266 (by omega) (by omega))))
                  else
                    (if h : i < 5167 then (if h : i < 5126 then checkRangeFast_sound m5i_br_chk_267 (by omega) (by omega) else (if h : i < 5150 then checkRangeFast_sound m5i_br_chk_268 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_269 (by omega) (by omega))) else (if h : i < 5194 then checkRangeFast_sound m5i_br_chk_270 (by omega) (by omega) else (if h : i < 5213 then checkRangeFast_sound m5i_br_chk_271 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_272 (by omega) (by omega))))
                else
                  if h : i < 5356 then
                    (if h : i < 5296 then (if h : i < 5252 then checkRangeFast_sound m5i_br_chk_273 (by omega) (by omega) else (if h : i < 5274 then checkRangeFast_sound m5i_br_chk_274 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_275 (by omega) (by omega))) else (if h : i < 5317 then checkRangeFast_sound m5i_br_chk_276 (by omega) (by omega) else (if h : i < 5341 then checkRangeFast_sound m5i_br_chk_277 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_278 (by omega) (by omega))))
                  else
                    (if h : i < 5418 then (if h : i < 5373 then checkRangeFast_sound m5i_br_chk_279 (by omega) (by omega) else (if h : i < 5396 then checkRangeFast_sound m5i_br_chk_280 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_281 (by omega) (by omega))) else (if h : i < 5441 then checkRangeFast_sound m5i_br_chk_282 (by omega) (by omega) else (if h : i < 5462 then checkRangeFast_sound m5i_br_chk_283 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_284 (by omega) (by omega))))
          else
            if h : i < 6353 then
              if h : i < 5874 then
                if h : i < 5682 then
                  if h : i < 5589 then
                    (if h : i < 5535 then (if h : i < 5498 then checkRangeFast_sound m5i_br_chk_285 (by omega) (by omega) else (if h : i < 5517 then checkRangeFast_sound m5i_br_chk_286 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_287 (by omega) (by omega))) else (if h : i < 5557 then checkRangeFast_sound m5i_br_chk_288 (by omega) (by omega) else (if h : i < 5577 then checkRangeFast_sound m5i_br_chk_289 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_290 (by omega) (by omega))))
                  else
                    (if h : i < 5636 then (if h : i < 5605 then checkRangeFast_sound m5i_br_chk_291 (by omega) (by omega) else (if h : i < 5621 then checkRangeFast_sound m5i_br_chk_292 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_293 (by omega) (by omega))) else (if h : i < 5650 then checkRangeFast_sound m5i_br_chk_294 (by omega) (by omega) else (if h : i < 5666 then checkRangeFast_sound m5i_br_chk_295 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_296 (by omega) (by omega))))
                else
                  if h : i < 5775 then
                    (if h : i < 5731 then (if h : i < 5694 then checkRangeFast_sound m5i_br_chk_297 (by omega) (by omega) else (if h : i < 5710 then checkRangeFast_sound m5i_br_chk_298 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_299 (by omega) (by omega))) else (if h : i < 5744 then checkRangeFast_sound m5i_br_chk_300 (by omega) (by omega) else (if h : i < 5759 then checkRangeFast_sound m5i_br_chk_301 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_302 (by omega) (by omega))))
                  else
                    (if h : i < 5816 then (if h : i < 5785 then checkRangeFast_sound m5i_br_chk_303 (by omega) (by omega) else (if h : i < 5801 then checkRangeFast_sound m5i_br_chk_304 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_305 (by omega) (by omega))) else (if h : i < 5839 then checkRangeFast_sound m5i_br_chk_306 (by omega) (by omega) else (if h : i < 5852 then checkRangeFast_sound m5i_br_chk_307 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_308 (by omega) (by omega))))
              else
                if h : i < 6110 then
                  if h : i < 6010 then
                    (if h : i < 5949 then (if h : i < 5897 then checkRangeFast_sound m5i_br_chk_309 (by omega) (by omega) else (if h : i < 5921 then checkRangeFast_sound m5i_br_chk_310 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_311 (by omega) (by omega))) else (if h : i < 5965 then checkRangeFast_sound m5i_br_chk_312 (by omega) (by omega) else (if h : i < 5989 then checkRangeFast_sound m5i_br_chk_313 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_314 (by omega) (by omega))))
                  else
                    (if h : i < 6060 then (if h : i < 6029 then checkRangeFast_sound m5i_br_chk_315 (by omega) (by omega) else (if h : i < 6043 then checkRangeFast_sound m5i_br_chk_316 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_317 (by omega) (by omega))) else (if h : i < 6076 then checkRangeFast_sound m5i_br_chk_318 (by omega) (by omega) else (if h : i < 6092 then checkRangeFast_sound m5i_br_chk_319 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_320 (by omega) (by omega))))
                else
                  if h : i < 6234 then
                    (if h : i < 6172 then (if h : i < 6134 then checkRangeFast_sound m5i_br_chk_321 (by omega) (by omega) else (if h : i < 6151 then checkRangeFast_sound m5i_br_chk_322 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_323 (by omega) (by omega))) else (if h : i < 6194 then checkRangeFast_sound m5i_br_chk_324 (by omega) (by omega) else (if h : i < 6217 then checkRangeFast_sound m5i_br_chk_325 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_326 (by omega) (by omega))))
                  else
                    (if h : i < 6300 then (if h : i < 6256 then checkRangeFast_sound m5i_br_chk_327 (by omega) (by omega) else (if h : i < 6279 then checkRangeFast_sound m5i_br_chk_328 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_329 (by omega) (by omega))) else (if h : i < 6314 then checkRangeFast_sound m5i_br_chk_330 (by omega) (by omega) else (if h : i < 6330 then checkRangeFast_sound m5i_br_chk_331 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_332 (by omega) (by omega))))
            else
              if h : i < 6794 then
                if h : i < 6567 then
                  if h : i < 6434 then
                    (if h : i < 6396 then (if h : i < 6368 then checkRangeFast_sound m5i_br_chk_333 (by omega) (by omega) else (if h : i < 6383 then checkRangeFast_sound m5i_br_chk_334 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_335 (by omega) (by omega))) else (if h : i < 6409 then checkRangeFast_sound m5i_br_chk_336 (by omega) (by omega) else (if h : i < 6424 then checkRangeFast_sound m5i_br_chk_337 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_338 (by omega) (by omega))))
                  else
                    (if h : i < 6504 then (if h : i < 6453 then checkRangeFast_sound m5i_br_chk_339 (by omega) (by omega) else (if h : i < 6470 then checkRangeFast_sound m5i_br_chk_340 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_341 (by omega) (by omega))) else (if h : i < 6528 then checkRangeFast_sound m5i_br_chk_342 (by omega) (by omega) else (if h : i < 6547 then checkRangeFast_sound m5i_br_chk_343 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_344 (by omega) (by omega))))
                else
                  if h : i < 6682 then
                    (if h : i < 6612 then (if h : i < 6582 then checkRangeFast_sound m5i_br_chk_345 (by omega) (by omega) else (if h : i < 6606 then checkRangeFast_sound m5i_br_chk_346 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_347 (by omega) (by omega))) else (if h : i < 6637 then checkRangeFast_sound m5i_br_chk_348 (by omega) (by omega) else (if h : i < 6660 then checkRangeFast_sound m5i_br_chk_349 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_350 (by omega) (by omega))))
                  else
                    (if h : i < 6730 then (if h : i < 6692 then checkRangeFast_sound m5i_br_chk_351 (by omega) (by omega) else (if h : i < 6708 then checkRangeFast_sound m5i_br_chk_352 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_353 (by omega) (by omega))) else (if h : i < 6754 then checkRangeFast_sound m5i_br_chk_354 (by omega) (by omega) else (if h : i < 6777 then checkRangeFast_sound m5i_br_chk_355 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_356 (by omega) (by omega))))
              else
                if h : i < 7047 then
                  if h : i < 6921 then
                    (if h : i < 6861 then (if h : i < 6820 then checkRangeFast_sound m5i_br_chk_357 (by omega) (by omega) else (if h : i < 6839 then checkRangeFast_sound m5i_br_chk_358 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_359 (by omega) (by omega))) else (if h : i < 6878 then checkRangeFast_sound m5i_br_chk_360 (by omega) (by omega) else (if h : i < 6900 then checkRangeFast_sound m5i_br_chk_361 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_362 (by omega) (by omega))))
                  else
                    (if h : i < 6979 then (if h : i < 6941 then checkRangeFast_sound m5i_br_chk_363 (by omega) (by omega) else (if h : i < 6964 then checkRangeFast_sound m5i_br_chk_364 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_365 (by omega) (by omega))) else (if h : i < 7003 then checkRangeFast_sound m5i_br_chk_366 (by omega) (by omega) else (if h : i < 7023 then checkRangeFast_sound m5i_br_chk_367 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_368 (by omega) (by omega))))
                else
                  if h : i < 7175 then
                    (if h : i < 7109 then (if h : i < 7068 then checkRangeFast_sound m5i_br_chk_369 (by omega) (by omega) else (if h : i < 7088 then checkRangeFast_sound m5i_br_chk_370 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_371 (by omega) (by omega))) else (if h : i < 7129 then checkRangeFast_sound m5i_br_chk_372 (by omega) (by omega) else (if h : i < 7153 then checkRangeFast_sound m5i_br_chk_373 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_374 (by omega) (by omega))))
                  else
                    (if h : i < 7235 then (if h : i < 7198 then checkRangeFast_sound m5i_br_chk_375 (by omega) (by omega) else (if h : i < 7221 then checkRangeFast_sound m5i_br_chk_376 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_377 (by omega) (by omega))) else (if h : i < 7250 then checkRangeFast_sound m5i_br_chk_378 (by omega) (by omega) else (if h : i < 7264 then checkRangeFast_sound m5i_br_chk_379 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_380 (by omega) (by omega))))
      else
        if h : i < 10965 then
          if h : i < 9120 then
            if h : i < 8198 then
              if h : i < 7718 then
                if h : i < 7489 then
                  if h : i < 7377 then
                    (if h : i < 7308 then (if h : i < 7296 then checkRangeFast_sound m5i_br_chk_381 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_382 (by omega) (by omega)) else (if h : i < 7331 then checkRangeFast_sound m5i_br_chk_383 (by omega) (by omega) else (if h : i < 7354 then checkRangeFast_sound m5i_br_chk_384 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_385 (by omega) (by omega))))
                  else
                    (if h : i < 7435 then (if h : i < 7396 then checkRangeFast_sound m5i_br_chk_386 (by omega) (by omega) else (if h : i < 7414 then checkRangeFast_sound m5i_br_chk_387 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_388 (by omega) (by omega))) else (if h : i < 7457 then checkRangeFast_sound m5i_br_chk_389 (by omega) (by omega) else (if h : i < 7469 then checkRangeFast_sound m5i_br_chk_390 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_391 (by omega) (by omega))))
                else
                  if h : i < 7598 then
                    (if h : i < 7543 then (if h : i < 7499 then checkRangeFast_sound m5i_br_chk_392 (by omega) (by omega) else (if h : i < 7522 then checkRangeFast_sound m5i_br_chk_393 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_394 (by omega) (by omega))) else (if h : i < 7566 then checkRangeFast_sound m5i_br_chk_395 (by omega) (by omega) else (if h : i < 7572 then checkRangeFast_sound m5i_br_chk_396 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_397 (by omega) (by omega))))
                  else
                    (if h : i < 7650 then (if h : i < 7618 then checkRangeFast_sound m5i_br_chk_398 (by omega) (by omega) else (if h : i < 7635 then checkRangeFast_sound m5i_br_chk_399 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_400 (by omega) (by omega))) else (if h : i < 7673 then checkRangeFast_sound m5i_br_chk_401 (by omega) (by omega) else (if h : i < 7696 then checkRangeFast_sound m5i_br_chk_402 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_403 (by omega) (by omega))))
              else
                if h : i < 7949 then
                  if h : i < 7828 then
                    (if h : i < 7772 then (if h : i < 7735 then checkRangeFast_sound m5i_br_chk_404 (by omega) (by omega) else (if h : i < 7750 then checkRangeFast_sound m5i_br_chk_405 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_406 (by omega) (by omega))) else (if h : i < 7795 then checkRangeFast_sound m5i_br_chk_407 (by omega) (by omega) else (if h : i < 7804 then checkRangeFast_sound m5i_br_chk_408 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_409 (by omega) (by omega))))
                  else
                    (if h : i < 7887 then (if h : i < 7847 then checkRangeFast_sound m5i_br_chk_410 (by omega) (by omega) else (if h : i < 7868 then checkRangeFast_sound m5i_br_chk_411 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_412 (by omega) (by omega))) else (if h : i < 7904 then checkRangeFast_sound m5i_br_chk_413 (by omega) (by omega) else (if h : i < 7930 then checkRangeFast_sound m5i_br_chk_414 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_415 (by omega) (by omega))))
                else
                  if h : i < 8074 then
                    (if h : i < 8010 then (if h : i < 7971 then checkRangeFast_sound m5i_br_chk_416 (by omega) (by omega) else (if h : i < 7988 then checkRangeFast_sound m5i_br_chk_417 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_418 (by omega) (by omega))) else (if h : i < 8031 then checkRangeFast_sound m5i_br_chk_419 (by omega) (by omega) else (if h : i < 8051 then checkRangeFast_sound m5i_br_chk_420 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_421 (by omega) (by omega))))
                  else
                    (if h : i < 8133 then (if h : i < 8089 then checkRangeFast_sound m5i_br_chk_422 (by omega) (by omega) else (if h : i < 8113 then checkRangeFast_sound m5i_br_chk_423 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_424 (by omega) (by omega))) else (if h : i < 8157 then checkRangeFast_sound m5i_br_chk_425 (by omega) (by omega) else (if h : i < 8178 then checkRangeFast_sound m5i_br_chk_426 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_427 (by omega) (by omega))))
            else
              if h : i < 8653 then
                if h : i < 8418 then
                  if h : i < 8331 then
                    (if h : i < 8263 then (if h : i < 8219 then checkRangeFast_sound m5i_br_chk_428 (by omega) (by omega) else (if h : i < 8239 then checkRangeFast_sound m5i_br_chk_429 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_430 (by omega) (by omega))) else (if h : i < 8285 then checkRangeFast_sound m5i_br_chk_431 (by omega) (by omega) else (if h : i < 8308 then checkRangeFast_sound m5i_br_chk_432 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_433 (by omega) (by omega))))
                  else
                    (if h : i < 8374 then (if h : i < 8345 then checkRangeFast_sound m5i_br_chk_434 (by omega) (by omega) else (if h : i < 8360 then checkRangeFast_sound m5i_br_chk_435 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_436 (by omega) (by omega))) else (if h : i < 8390 then checkRangeFast_sound m5i_br_chk_437 (by omega) (by omega) else (if h : i < 8406 then checkRangeFast_sound m5i_br_chk_438 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_439 (by omega) (by omega))))
                else
                  if h : i < 8545 then
                    (if h : i < 8487 then (if h : i < 8441 then checkRangeFast_sound m5i_br_chk_440 (by omega) (by omega) else (if h : i < 8464 then checkRangeFast_sound m5i_br_chk_441 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_442 (by omega) (by omega))) else (if h : i < 8506 then checkRangeFast_sound m5i_br_chk_443 (by omega) (by omega) else (if h : i < 8524 then checkRangeFast_sound m5i_br_chk_444 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_445 (by omega) (by omega))))
                  else
                    (if h : i < 8599 then (if h : i < 8567 then checkRangeFast_sound m5i_br_chk_446 (by omega) (by omega) else (if h : i < 8579 then checkRangeFast_sound m5i_br_chk_447 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_448 (by omega) (by omega))) else (if h : i < 8609 then checkRangeFast_sound m5i_br_chk_449 (by omega) (by omega) else (if h : i < 8632 then checkRangeFast_sound m5i_br_chk_450 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_451 (by omega) (by omega))))
              else
                if h : i < 8882 then
                  if h : i < 8760 then
                    (if h : i < 8708 then (if h : i < 8676 then checkRangeFast_sound m5i_br_chk_452 (by omega) (by omega) else (if h : i < 8682 then checkRangeFast_sound m5i_br_chk_453 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_454 (by omega) (by omega))) else (if h : i < 8728 then checkRangeFast_sound m5i_br_chk_455 (by omega) (by omega) else (if h : i < 8745 then checkRangeFast_sound m5i_br_chk_456 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_457 (by omega) (by omega))))
                  else
                    (if h : i < 8828 then (if h : i < 8783 then checkRangeFast_sound m5i_br_chk_458 (by omega) (by omega) else (if h : i < 8806 then checkRangeFast_sound m5i_br_chk_459 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_460 (by omega) (by omega))) else (if h : i < 8845 then checkRangeFast_sound m5i_br_chk_461 (by omega) (by omega) else (if h : i < 8860 then checkRangeFast_sound m5i_br_chk_462 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_463 (by omega) (by omega))))
                else
                  if h : i < 8997 then
                    (if h : i < 8938 then (if h : i < 8905 then checkRangeFast_sound m5i_br_chk_464 (by omega) (by omega) else (if h : i < 8914 then checkRangeFast_sound m5i_br_chk_465 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_466 (by omega) (by omega))) else (if h : i < 8957 then checkRangeFast_sound m5i_br_chk_467 (by omega) (by omega) else (if h : i < 8978 then checkRangeFast_sound m5i_br_chk_468 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_469 (by omega) (by omega))))
                  else
                    (if h : i < 9059 then (if h : i < 9014 then checkRangeFast_sound m5i_br_chk_470 (by omega) (by omega) else (if h : i < 9040 then checkRangeFast_sound m5i_br_chk_471 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_472 (by omega) (by omega))) else (if h : i < 9081 then checkRangeFast_sound m5i_br_chk_473 (by omega) (by omega) else (if h : i < 9098 then checkRangeFast_sound m5i_br_chk_474 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_475 (by omega) (by omega))))
          else
            if h : i < 10024 then
              if h : i < 9574 then
                if h : i < 9349 then
                  if h : i < 9223 then
                    (if h : i < 9161 then (if h : i < 9141 then checkRangeFast_sound m5i_br_chk_476 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_477 (by omega) (by omega)) else (if h : i < 9184 then checkRangeFast_sound m5i_br_chk_478 (by omega) (by omega) else (if h : i < 9199 then checkRangeFast_sound m5i_br_chk_479 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_480 (by omega) (by omega))))
                  else
                    (if h : i < 9288 then (if h : i < 9243 then checkRangeFast_sound m5i_br_chk_481 (by omega) (by omega) else (if h : i < 9267 then checkRangeFast_sound m5i_br_chk_482 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_483 (by omega) (by omega))) else (if h : i < 9308 then checkRangeFast_sound m5i_br_chk_484 (by omega) (by omega) else (if h : i < 9329 then checkRangeFast_sound m5i_br_chk_485 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_486 (by omega) (by omega))))
                else
                  if h : i < 9470 then
                    (if h : i < 9418 then (if h : i < 9373 then checkRangeFast_sound m5i_br_chk_487 (by omega) (by omega) else (if h : i < 9395 then checkRangeFast_sound m5i_br_chk_488 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_489 (by omega) (by omega))) else (if h : i < 9441 then checkRangeFast_sound m5i_br_chk_490 (by omega) (by omega) else (if h : i < 9455 then checkRangeFast_sound m5i_br_chk_491 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_492 (by omega) (by omega))))
                  else
                    (if h : i < 9516 then (if h : i < 9484 then checkRangeFast_sound m5i_br_chk_493 (by omega) (by omega) else (if h : i < 9500 then checkRangeFast_sound m5i_br_chk_494 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_495 (by omega) (by omega))) else (if h : i < 9528 then checkRangeFast_sound m5i_br_chk_496 (by omega) (by omega) else (if h : i < 9551 then checkRangeFast_sound m5i_br_chk_497 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_498 (by omega) (by omega))))
              else
                if h : i < 9792 then
                  if h : i < 9689 then
                    (if h : i < 9634 then (if h : i < 9597 then checkRangeFast_sound m5i_br_chk_499 (by omega) (by omega) else (if h : i < 9616 then checkRangeFast_sound m5i_br_chk_500 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_501 (by omega) (by omega))) else (if h : i < 9655 then checkRangeFast_sound m5i_br_chk_502 (by omega) (by omega) else (if h : i < 9677 then checkRangeFast_sound m5i_br_chk_503 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_504 (by omega) (by omega))))
                  else
                    (if h : i < 9742 then (if h : i < 9709 then checkRangeFast_sound m5i_br_chk_505 (by omega) (by omega) else (if h : i < 9719 then checkRangeFast_sound m5i_br_chk_506 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_507 (by omega) (by omega))) else (if h : i < 9763 then checkRangeFast_sound m5i_br_chk_508 (by omega) (by omega) else (if h : i < 9786 then checkRangeFast_sound m5i_br_chk_509 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_510 (by omega) (by omega))))
                else
                  if h : i < 9916 then
                    (if h : i < 9855 then (if h : i < 9818 then checkRangeFast_sound m5i_br_chk_511 (by omega) (by omega) else (if h : i < 9838 then checkRangeFast_sound m5i_br_chk_512 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_513 (by omega) (by omega))) else (if h : i < 9870 then checkRangeFast_sound m5i_br_chk_514 (by omega) (by omega) else (if h : i < 9893 then checkRangeFast_sound m5i_br_chk_515 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_516 (by omega) (by omega))))
                  else
                    (if h : i < 9970 then (if h : i < 9938 then checkRangeFast_sound m5i_br_chk_517 (by omega) (by omega) else (if h : i < 9955 then checkRangeFast_sound m5i_br_chk_518 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_519 (by omega) (by omega))) else (if h : i < 9992 then checkRangeFast_sound m5i_br_chk_520 (by omega) (by omega) else (if h : i < 10015 then checkRangeFast_sound m5i_br_chk_521 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_522 (by omega) (by omega))))
            else
              if h : i < 10528 then
                if h : i < 10271 then
                  if h : i < 10150 then
                    (if h : i < 10088 then (if h : i < 10048 then checkRangeFast_sound m5i_br_chk_523 (by omega) (by omega) else (if h : i < 10067 then checkRangeFast_sound m5i_br_chk_524 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_525 (by omega) (by omega))) else (if h : i < 10107 then checkRangeFast_sound m5i_br_chk_526 (by omega) (by omega) else (if h : i < 10124 then checkRangeFast_sound m5i_br_chk_527 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_528 (by omega) (by omega))))
                  else
                    (if h : i < 10208 then (if h : i < 10169 then checkRangeFast_sound m5i_br_chk_529 (by omega) (by omega) else (if h : i < 10191 then checkRangeFast_sound m5i_br_chk_530 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_531 (by omega) (by omega))) else (if h : i < 10230 then checkRangeFast_sound m5i_br_chk_532 (by omega) (by omega) else (if h : i < 10251 then checkRangeFast_sound m5i_br_chk_533 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_534 (by omega) (by omega))))
                else
                  if h : i < 10398 then
                    (if h : i < 10333 then (if h : i < 10294 then checkRangeFast_sound m5i_br_chk_535 (by omega) (by omega) else (if h : i < 10309 then checkRangeFast_sound m5i_br_chk_536 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_537 (by omega) (by omega))) else (if h : i < 10353 then checkRangeFast_sound m5i_br_chk_538 (by omega) (by omega) else (if h : i < 10377 then checkRangeFast_sound m5i_br_chk_539 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_540 (by omega) (by omega))))
                  else
                    (if h : i < 10459 then (if h : i < 10418 then checkRangeFast_sound m5i_br_chk_541 (by omega) (by omega) else (if h : i < 10439 then checkRangeFast_sound m5i_br_chk_542 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_543 (by omega) (by omega))) else (if h : i < 10483 then checkRangeFast_sound m5i_br_chk_544 (by omega) (by omega) else (if h : i < 10505 then checkRangeFast_sound m5i_br_chk_545 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_546 (by omega) (by omega))))
              else
                if h : i < 10744 then
                  if h : i < 10626 then
                    (if h : i < 10580 then (if h : i < 10551 then checkRangeFast_sound m5i_br_chk_547 (by omega) (by omega) else (if h : i < 10565 then checkRangeFast_sound m5i_br_chk_548 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_549 (by omega) (by omega))) else (if h : i < 10594 then checkRangeFast_sound m5i_br_chk_550 (by omega) (by omega) else (if h : i < 10610 then checkRangeFast_sound m5i_br_chk_551 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_552 (by omega) (by omega))))
                  else
                    (if h : i < 10684 then (if h : i < 10638 then checkRangeFast_sound m5i_br_chk_553 (by omega) (by omega) else (if h : i < 10661 then checkRangeFast_sound m5i_br_chk_554 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_555 (by omega) (by omega))) else (if h : i < 10707 then checkRangeFast_sound m5i_br_chk_556 (by omega) (by omega) else (if h : i < 10726 then checkRangeFast_sound m5i_br_chk_557 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_558 (by omega) (by omega))))
                else
                  if h : i < 10852 then
                    (if h : i < 10799 then (if h : i < 10765 then checkRangeFast_sound m5i_br_chk_559 (by omega) (by omega) else (if h : i < 10787 then checkRangeFast_sound m5i_br_chk_560 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_561 (by omega) (by omega))) else (if h : i < 10819 then checkRangeFast_sound m5i_br_chk_562 (by omega) (by omega) else (if h : i < 10829 then checkRangeFast_sound m5i_br_chk_563 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_564 (by omega) (by omega))))
                  else
                    (if h : i < 10902 then (if h : i < 10873 then checkRangeFast_sound m5i_br_chk_565 (by omega) (by omega) else (if h : i < 10896 then checkRangeFast_sound m5i_br_chk_566 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_567 (by omega) (by omega))) else (if h : i < 10928 then checkRangeFast_sound m5i_br_chk_568 (by omega) (by omega) else (if h : i < 10948 then checkRangeFast_sound m5i_br_chk_569 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_570 (by omega) (by omega))))
        else
          if h : i < 12830 then
            if h : i < 11897 then
              if h : i < 11419 then
                if h : i < 11177 then
                  if h : i < 11065 then
                    (if h : i < 11003 then (if h : i < 10980 then checkRangeFast_sound m5i_br_chk_571 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_572 (by omega) (by omega)) else (if h : i < 11026 then checkRangeFast_sound m5i_br_chk_573 (by omega) (by omega) else (if h : i < 11048 then checkRangeFast_sound m5i_br_chk_574 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_575 (by omega) (by omega))))
                  else
                    (if h : i < 11125 then (if h : i < 11080 then checkRangeFast_sound m5i_br_chk_576 (by omega) (by omega) else (if h : i < 11102 then checkRangeFast_sound m5i_br_chk_577 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_578 (by omega) (by omega))) else (if h : i < 11134 then checkRangeFast_sound m5i_br_chk_579 (by omega) (by omega) else (if h : i < 11158 then checkRangeFast_sound m5i_br_chk_580 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_581 (by omega) (by omega))))
                else
                  if h : i < 11301 then
                    (if h : i < 11234 then (if h : i < 11198 then checkRangeFast_sound m5i_br_chk_582 (by omega) (by omega) else (if h : i < 11217 then checkRangeFast_sound m5i_br_chk_583 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_584 (by omega) (by omega))) else (if h : i < 11260 then checkRangeFast_sound m5i_br_chk_585 (by omega) (by omega) else (if h : i < 11279 then checkRangeFast_sound m5i_br_chk_586 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_587 (by omega) (by omega))))
                  else
                    (if h : i < 11361 then (if h : i < 11318 then checkRangeFast_sound m5i_br_chk_588 (by omega) (by omega) else (if h : i < 11340 then checkRangeFast_sound m5i_br_chk_589 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_590 (by omega) (by omega))) else (if h : i < 11381 then checkRangeFast_sound m5i_br_chk_591 (by omega) (by omega) else (if h : i < 11404 then checkRangeFast_sound m5i_br_chk_592 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_593 (by omega) (by omega))))
              else
                if h : i < 11675 then
                  if h : i < 11549 then
                    (if h : i < 11487 then (if h : i < 11443 then checkRangeFast_sound m5i_br_chk_594 (by omega) (by omega) else (if h : i < 11463 then checkRangeFast_sound m5i_br_chk_595 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_596 (by omega) (by omega))) else (if h : i < 11508 then checkRangeFast_sound m5i_br_chk_597 (by omega) (by omega) else (if h : i < 11528 then checkRangeFast_sound m5i_br_chk_598 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_599 (by omega) (by omega))))
                  else
                    (if h : i < 11615 then (if h : i < 11569 then checkRangeFast_sound m5i_br_chk_600 (by omega) (by omega) else (if h : i < 11593 then checkRangeFast_sound m5i_br_chk_601 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_602 (by omega) (by omega))) else (if h : i < 11638 then checkRangeFast_sound m5i_br_chk_603 (by omega) (by omega) else (if h : i < 11661 then checkRangeFast_sound m5i_br_chk_604 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_605 (by omega) (by omega))))
                else
                  if h : i < 11771 then
                    (if h : i < 11720 then (if h : i < 11690 then checkRangeFast_sound m5i_br_chk_606 (by omega) (by omega) else (if h : i < 11704 then checkRangeFast_sound m5i_br_chk_607 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_608 (by omega) (by omega))) else (if h : i < 11736 then checkRangeFast_sound m5i_br_chk_609 (by omega) (by omega) else (if h : i < 11748 then checkRangeFast_sound m5i_br_chk_610 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_611 (by omega) (by omega))))
                  else
                    (if h : i < 11836 then (if h : i < 11794 then checkRangeFast_sound m5i_br_chk_612 (by omega) (by omega) else (if h : i < 11817 then checkRangeFast_sound m5i_br_chk_613 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_614 (by omega) (by omega))) else (if h : i < 11854 then checkRangeFast_sound m5i_br_chk_615 (by omega) (by omega) else (if h : i < 11875 then checkRangeFast_sound m5i_br_chk_616 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_617 (by omega) (by omega))))
            else
              if h : i < 12344 then
                if h : i < 12113 then
                  if h : i < 12006 then
                    (if h : i < 11939 then (if h : i < 11909 then checkRangeFast_sound m5i_br_chk_618 (by omega) (by omega) else (if h : i < 11929 then checkRangeFast_sound m5i_br_chk_619 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_620 (by omega) (by omega))) else (if h : i < 11962 then checkRangeFast_sound m5i_br_chk_621 (by omega) (by omega) else (if h : i < 11983 then checkRangeFast_sound m5i_br_chk_622 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_623 (by omega) (by omega))))
                  else
                    (if h : i < 12058 then (if h : i < 12012 then checkRangeFast_sound m5i_br_chk_624 (by omega) (by omega) else (if h : i < 12038 then checkRangeFast_sound m5i_br_chk_625 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_626 (by omega) (by omega))) else (if h : i < 12075 then checkRangeFast_sound m5i_br_chk_627 (by omega) (by omega) else (if h : i < 12090 then checkRangeFast_sound m5i_br_chk_628 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_629 (by omega) (by omega))))
                else
                  if h : i < 12235 then
                    (if h : i < 12175 then (if h : i < 12136 then checkRangeFast_sound m5i_br_chk_630 (by omega) (by omega) else (if h : i < 12158 then checkRangeFast_sound m5i_br_chk_631 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_632 (by omega) (by omega))) else (if h : i < 12190 then checkRangeFast_sound m5i_br_chk_633 (by omega) (by omega) else (if h : i < 12212 then checkRangeFast_sound m5i_br_chk_634 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_635 (by omega) (by omega))))
                  else
                    (if h : i < 12287 then (if h : i < 12244 then checkRangeFast_sound m5i_br_chk_636 (by omega) (by omega) else (if h : i < 12268 then checkRangeFast_sound m5i_br_chk_637 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_638 (by omega) (by omega))) else (if h : i < 12308 then checkRangeFast_sound m5i_br_chk_639 (by omega) (by omega) else (if h : i < 12327 then checkRangeFast_sound m5i_br_chk_640 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_641 (by omega) (by omega))))
              else
                if h : i < 12597 then
                  if h : i < 12471 then
                    (if h : i < 12411 then (if h : i < 12370 then checkRangeFast_sound m5i_br_chk_642 (by omega) (by omega) else (if h : i < 12389 then checkRangeFast_sound m5i_br_chk_643 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_644 (by omega) (by omega))) else (if h : i < 12428 then checkRangeFast_sound m5i_br_chk_645 (by omega) (by omega) else (if h : i < 12450 then checkRangeFast_sound m5i_br_chk_646 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_647 (by omega) (by omega))))
                  else
                    (if h : i < 12529 then (if h : i < 12491 then checkRangeFast_sound m5i_br_chk_648 (by omega) (by omega) else (if h : i < 12514 then checkRangeFast_sound m5i_br_chk_649 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_650 (by omega) (by omega))) else (if h : i < 12553 then checkRangeFast_sound m5i_br_chk_651 (by omega) (by omega) else (if h : i < 12573 then checkRangeFast_sound m5i_br_chk_652 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_653 (by omega) (by omega))))
                else
                  if h : i < 12725 then
                    (if h : i < 12659 then (if h : i < 12618 then checkRangeFast_sound m5i_br_chk_654 (by omega) (by omega) else (if h : i < 12638 then checkRangeFast_sound m5i_br_chk_655 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_656 (by omega) (by omega))) else (if h : i < 12679 then checkRangeFast_sound m5i_br_chk_657 (by omega) (by omega) else (if h : i < 12703 then checkRangeFast_sound m5i_br_chk_658 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_659 (by omega) (by omega))))
                  else
                    (if h : i < 12785 then (if h : i < 12748 then checkRangeFast_sound m5i_br_chk_660 (by omega) (by omega) else (if h : i < 12771 then checkRangeFast_sound m5i_br_chk_661 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_662 (by omega) (by omega))) else (if h : i < 12800 then checkRangeFast_sound m5i_br_chk_663 (by omega) (by omega) else (if h : i < 12814 then checkRangeFast_sound m5i_br_chk_664 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_665 (by omega) (by omega))))
          else
            if h : i < 13769 then
              if h : i < 13285 then
                if h : i < 13049 then
                  if h : i < 12946 then
                    (if h : i < 12881 then (if h : i < 12846 then checkRangeFast_sound m5i_br_chk_666 (by omega) (by omega) else (if h : i < 12858 then checkRangeFast_sound m5i_br_chk_667 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_668 (by omega) (by omega))) else (if h : i < 12904 then checkRangeFast_sound m5i_br_chk_669 (by omega) (by omega) else (if h : i < 12927 then checkRangeFast_sound m5i_br_chk_670 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_671 (by omega) (by omega))))
                  else
                    (if h : i < 13007 then (if h : i < 12964 then checkRangeFast_sound m5i_br_chk_672 (by omega) (by omega) else (if h : i < 12985 then checkRangeFast_sound m5i_br_chk_673 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_674 (by omega) (by omega))) else (if h : i < 13019 then checkRangeFast_sound m5i_br_chk_675 (by omega) (by omega) else (if h : i < 13039 then checkRangeFast_sound m5i_br_chk_676 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_677 (by omega) (by omega))))
                else
                  if h : i < 13168 then
                    (if h : i < 13116 then (if h : i < 13072 then checkRangeFast_sound m5i_br_chk_678 (by omega) (by omega) else (if h : i < 13093 then checkRangeFast_sound m5i_br_chk_679 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_680 (by omega) (by omega))) else (if h : i < 13122 then checkRangeFast_sound m5i_br_chk_681 (by omega) (by omega) else (if h : i < 13148 then checkRangeFast_sound m5i_br_chk_682 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_683 (by omega) (by omega))))
                  else
                    (if h : i < 13223 then (if h : i < 13185 then checkRangeFast_sound m5i_br_chk_684 (by omega) (by omega) else (if h : i < 13200 then checkRangeFast_sound m5i_br_chk_685 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_686 (by omega) (by omega))) else (if h : i < 13246 then checkRangeFast_sound m5i_br_chk_687 (by omega) (by omega) else (if h : i < 13268 then checkRangeFast_sound m5i_br_chk_688 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_689 (by omega) (by omega))))
              else
                if h : i < 13521 then
                  if h : i < 13397 then
                    (if h : i < 13345 then (if h : i < 13300 then checkRangeFast_sound m5i_br_chk_690 (by omega) (by omega) else (if h : i < 13322 then checkRangeFast_sound m5i_br_chk_691 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_692 (by omega) (by omega))) else (if h : i < 13354 then checkRangeFast_sound m5i_br_chk_693 (by omega) (by omega) else (if h : i < 13378 then checkRangeFast_sound m5i_br_chk_694 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_695 (by omega) (by omega))))
                  else
                    (if h : i < 13454 then (if h : i < 13418 then checkRangeFast_sound m5i_br_chk_696 (by omega) (by omega) else (if h : i < 13437 then checkRangeFast_sound m5i_br_chk_697 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_698 (by omega) (by omega))) else (if h : i < 13480 then checkRangeFast_sound m5i_br_chk_699 (by omega) (by omega) else (if h : i < 13499 then checkRangeFast_sound m5i_br_chk_700 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_701 (by omega) (by omega))))
                else
                  if h : i < 13639 then
                    (if h : i < 13581 then (if h : i < 13538 then checkRangeFast_sound m5i_br_chk_702 (by omega) (by omega) else (if h : i < 13560 then checkRangeFast_sound m5i_br_chk_703 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_704 (by omega) (by omega))) else (if h : i < 13601 then checkRangeFast_sound m5i_br_chk_705 (by omega) (by omega) else (if h : i < 13624 then checkRangeFast_sound m5i_br_chk_706 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_707 (by omega) (by omega))))
                  else
                    (if h : i < 13707 then (if h : i < 13663 then checkRangeFast_sound m5i_br_chk_708 (by omega) (by omega) else (if h : i < 13683 then checkRangeFast_sound m5i_br_chk_709 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_710 (by omega) (by omega))) else (if h : i < 13728 then checkRangeFast_sound m5i_br_chk_711 (by omega) (by omega) else (if h : i < 13748 then checkRangeFast_sound m5i_br_chk_712 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_713 (by omega) (by omega))))
            else
              if h : i < 14226 then
                if h : i < 13991 then
                  if h : i < 13895 then
                    (if h : i < 13835 then (if h : i < 13789 then checkRangeFast_sound m5i_br_chk_714 (by omega) (by omega) else (if h : i < 13813 then checkRangeFast_sound m5i_br_chk_715 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_716 (by omega) (by omega))) else (if h : i < 13858 then checkRangeFast_sound m5i_br_chk_717 (by omega) (by omega) else (if h : i < 13881 then checkRangeFast_sound m5i_br_chk_718 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_719 (by omega) (by omega))))
                  else
                    (if h : i < 13940 then (if h : i < 13910 then checkRangeFast_sound m5i_br_chk_720 (by omega) (by omega) else (if h : i < 13924 then checkRangeFast_sound m5i_br_chk_721 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_722 (by omega) (by omega))) else (if h : i < 13956 then checkRangeFast_sound m5i_br_chk_723 (by omega) (by omega) else (if h : i < 13968 then checkRangeFast_sound m5i_br_chk_724 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_725 (by omega) (by omega))))
                else
                  if h : i < 14117 then
                    (if h : i < 14056 then (if h : i < 14014 then checkRangeFast_sound m5i_br_chk_726 (by omega) (by omega) else (if h : i < 14037 then checkRangeFast_sound m5i_br_chk_727 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_728 (by omega) (by omega))) else (if h : i < 14074 then checkRangeFast_sound m5i_br_chk_729 (by omega) (by omega) else (if h : i < 14095 then checkRangeFast_sound m5i_br_chk_730 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_731 (by omega) (by omega))))
                  else
                    (if h : i < 14159 then (if h : i < 14129 then checkRangeFast_sound m5i_br_chk_732 (by omega) (by omega) else (if h : i < 14149 then checkRangeFast_sound m5i_br_chk_733 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_734 (by omega) (by omega))) else (if h : i < 14182 then checkRangeFast_sound m5i_br_chk_735 (by omega) (by omega) else (if h : i < 14203 then checkRangeFast_sound m5i_br_chk_736 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_737 (by omega) (by omega))))
              else
                if h : i < 14455 then
                  if h : i < 14333 then
                    (if h : i < 14278 then (if h : i < 14232 then checkRangeFast_sound m5i_br_chk_738 (by omega) (by omega) else (if h : i < 14258 then checkRangeFast_sound m5i_br_chk_739 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_740 (by omega) (by omega))) else (if h : i < 14295 then checkRangeFast_sound m5i_br_chk_741 (by omega) (by omega) else (if h : i < 14310 then checkRangeFast_sound m5i_br_chk_742 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_743 (by omega) (by omega))))
                  else
                    (if h : i < 14395 then (if h : i < 14356 then checkRangeFast_sound m5i_br_chk_744 (by omega) (by omega) else (if h : i < 14378 then checkRangeFast_sound m5i_br_chk_745 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_746 (by omega) (by omega))) else (if h : i < 14410 then checkRangeFast_sound m5i_br_chk_747 (by omega) (by omega) else (if h : i < 14432 then checkRangeFast_sound m5i_br_chk_748 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_749 (by omega) (by omega))))
                else
                  if h : i < 14564 then
                    (if h : i < 14507 then (if h : i < 14464 then checkRangeFast_sound m5i_br_chk_750 (by omega) (by omega) else (if h : i < 14488 then checkRangeFast_sound m5i_br_chk_751 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_752 (by omega) (by omega))) else (if h : i < 14528 then checkRangeFast_sound m5i_br_chk_753 (by omega) (by omega) else (if h : i < 14547 then checkRangeFast_sound m5i_br_chk_754 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_755 (by omega) (by omega))))
                  else
                    (if h : i < 14631 then (if h : i < 14590 then checkRangeFast_sound m5i_br_chk_756 (by omega) (by omega) else (if h : i < 14609 then checkRangeFast_sound m5i_br_chk_757 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_758 (by omega) (by omega))) else (if h : i < 14648 then checkRangeFast_sound m5i_br_chk_759 (by omega) (by omega) else (if h : i < 14670 then checkRangeFast_sound m5i_br_chk_760 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_761 (by omega) (by omega))))
private theorem m5i_br_all_1 : ∀ i, 14691 ≤ i → i < 29077 → (m5i_checkBrAt) i = true := fun i hlo hi =>
      if h : i < 22017 then
        if h : i < 18363 then
          if h : i < 16519 then
            if h : i < 15609 then
              if h : i < 15147 then
                if h : i < 14923 then
                  if h : i < 14793 then
                    (if h : i < 14734 then (if h : i < 14711 then checkRangeFast_sound m5i_br_chk_762 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_763 (by omega) (by omega)) else (if h : i < 14749 then checkRangeFast_sound m5i_br_chk_764 (by omega) (by omega) else (if h : i < 14773 then checkRangeFast_sound m5i_br_chk_765 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_766 (by omega) (by omega))))
                  else
                    (if h : i < 14858 then (if h : i < 14817 then checkRangeFast_sound m5i_br_chk_767 (by omega) (by omega) else (if h : i < 14838 then checkRangeFast_sound m5i_br_chk_768 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_769 (by omega) (by omega))) else (if h : i < 14879 then checkRangeFast_sound m5i_br_chk_770 (by omega) (by omega) else (if h : i < 14899 then checkRangeFast_sound m5i_br_chk_771 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_772 (by omega) (by omega))))
                else
                  if h : i < 15034 then
                    (if h : i < 14991 then (if h : i < 14945 then checkRangeFast_sound m5i_br_chk_773 (by omega) (by omega) else (if h : i < 14968 then checkRangeFast_sound m5i_br_chk_774 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_775 (by omega) (by omega))) else (if h : i < 15005 then checkRangeFast_sound m5i_br_chk_776 (by omega) (by omega) else (if h : i < 15020 then checkRangeFast_sound m5i_br_chk_777 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_778 (by omega) (by omega))))
                  else
                    (if h : i < 15078 then (if h : i < 15050 then checkRangeFast_sound m5i_br_chk_779 (by omega) (by omega) else (if h : i < 15066 then checkRangeFast_sound m5i_br_chk_780 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_781 (by omega) (by omega))) else (if h : i < 15101 then checkRangeFast_sound m5i_br_chk_782 (by omega) (by omega) else (if h : i < 15124 then checkRangeFast_sound m5i_br_chk_783 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_784 (by omega) (by omega))))
              else
                if h : i < 15367 then
                  if h : i < 15259 then
                    (if h : i < 15205 then (if h : i < 15166 then checkRangeFast_sound m5i_br_chk_785 (by omega) (by omega) else (if h : i < 15184 then checkRangeFast_sound m5i_br_chk_786 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_787 (by omega) (by omega))) else (if h : i < 15227 then checkRangeFast_sound m5i_br_chk_788 (by omega) (by omega) else (if h : i < 15239 then checkRangeFast_sound m5i_br_chk_789 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_790 (by omega) (by omega))))
                  else
                    (if h : i < 15313 then (if h : i < 15269 then checkRangeFast_sound m5i_br_chk_791 (by omega) (by omega) else (if h : i < 15292 then checkRangeFast_sound m5i_br_chk_792 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_793 (by omega) (by omega))) else (if h : i < 15336 then checkRangeFast_sound m5i_br_chk_794 (by omega) (by omega) else (if h : i < 15342 then checkRangeFast_sound m5i_br_chk_795 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_796 (by omega) (by omega))))
                else
                  if h : i < 15484 then
                    (if h : i < 15427 then (if h : i < 15391 then checkRangeFast_sound m5i_br_chk_797 (by omega) (by omega) else (if h : i < 15404 then checkRangeFast_sound m5i_br_chk_798 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_799 (by omega) (by omega))) else (if h : i < 15443 then checkRangeFast_sound m5i_br_chk_800 (by omega) (by omega) else (if h : i < 15463 then checkRangeFast_sound m5i_br_chk_801 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_802 (by omega) (by omega))))
                  else
                    (if h : i < 15544 then (if h : i < 15496 then checkRangeFast_sound m5i_br_chk_803 (by omega) (by omega) else (if h : i < 15520 then checkRangeFast_sound m5i_br_chk_804 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_805 (by omega) (by omega))) else (if h : i < 15567 then checkRangeFast_sound m5i_br_chk_806 (by omega) (by omega) else (if h : i < 15585 then checkRangeFast_sound m5i_br_chk_807 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_808 (by omega) (by omega))))
            else
              if h : i < 16033 then
                if h : i < 15856 then
                  if h : i < 15739 then
                    (if h : i < 15669 then (if h : i < 15632 then checkRangeFast_sound m5i_br_chk_809 (by omega) (by omega) else (if h : i < 15645 then checkRangeFast_sound m5i_br_chk_810 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_811 (by omega) (by omega))) else (if h : i < 15693 then checkRangeFast_sound m5i_br_chk_812 (by omega) (by omega) else (if h : i < 15715 then checkRangeFast_sound m5i_br_chk_813 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_814 (by omega) (by omega))))
                  else
                    (if h : i < 15804 then (if h : i < 15758 then checkRangeFast_sound m5i_br_chk_815 (by omega) (by omega) else (if h : i < 15782 then checkRangeFast_sound m5i_br_chk_816 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_817 (by omega) (by omega))) else (if h : i < 15828 then checkRangeFast_sound m5i_br_chk_818 (by omega) (by omega) else (if h : i < 15848 then checkRangeFast_sound m5i_br_chk_819 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_820 (by omega) (by omega))))
                else
                  if h : i < 15947 then
                    (if h : i < 15903 then (if h : i < 15872 then checkRangeFast_sound m5i_br_chk_821 (by omega) (by omega) else (if h : i < 15880 then checkRangeFast_sound m5i_br_chk_822 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_823 (by omega) (by omega))) else (if h : i < 15921 then checkRangeFast_sound m5i_br_chk_824 (by omega) (by omega) else (if h : i < 15929 then checkRangeFast_sound m5i_br_chk_825 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_826 (by omega) (by omega))))
                  else
                    (if h : i < 15982 then (if h : i < 15957 then checkRangeFast_sound m5i_br_chk_827 (by omega) (by omega) else (if h : i < 15974 then checkRangeFast_sound m5i_br_chk_828 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_829 (by omega) (by omega))) else (if h : i < 16002 then checkRangeFast_sound m5i_br_chk_830 (by omega) (by omega) else (if h : i < 16023 then checkRangeFast_sound m5i_br_chk_831 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_832 (by omega) (by omega))))
              else
                if h : i < 16264 then
                  if h : i < 16136 then
                    (if h : i < 16092 then (if h : i < 16056 then checkRangeFast_sound m5i_br_chk_833 (by omega) (by omega) else (if h : i < 16077 then checkRangeFast_sound m5i_br_chk_834 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_835 (by omega) (by omega))) else (if h : i < 16110 then checkRangeFast_sound m5i_br_chk_836 (by omega) (by omega) else (if h : i < 16128 then checkRangeFast_sound m5i_br_chk_837 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_838 (by omega) (by omega))))
                  else
                    (if h : i < 16198 then (if h : i < 16158 then checkRangeFast_sound m5i_br_chk_839 (by omega) (by omega) else (if h : i < 16174 then checkRangeFast_sound m5i_br_chk_840 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_841 (by omega) (by omega))) else (if h : i < 16220 then checkRangeFast_sound m5i_br_chk_842 (by omega) (by omega) else (if h : i < 16243 then checkRangeFast_sound m5i_br_chk_843 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_844 (by omega) (by omega))))
                else
                  if h : i < 16391 then
                    (if h : i < 16325 then (if h : i < 16285 then checkRangeFast_sound m5i_br_chk_845 (by omega) (by omega) else (if h : i < 16308 then checkRangeFast_sound m5i_br_chk_846 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_847 (by omega) (by omega))) else (if h : i < 16344 then checkRangeFast_sound m5i_br_chk_848 (by omega) (by omega) else (if h : i < 16367 then checkRangeFast_sound m5i_br_chk_849 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_850 (by omega) (by omega))))
                  else
                    (if h : i < 16456 then (if h : i < 16412 then checkRangeFast_sound m5i_br_chk_851 (by omega) (by omega) else (if h : i < 16434 then checkRangeFast_sound m5i_br_chk_852 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_853 (by omega) (by omega))) else (if h : i < 16476 then checkRangeFast_sound m5i_br_chk_854 (by omega) (by omega) else (if h : i < 16500 then checkRangeFast_sound m5i_br_chk_855 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_856 (by omega) (by omega))))
          else
            if h : i < 17452 then
              if h : i < 16970 then
                if h : i < 16761 then
                  if h : i < 16627 then
                    (if h : i < 16560 then (if h : i < 16531 then checkRangeFast_sound m5i_br_chk_857 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_858 (by omega) (by omega)) else (if h : i < 16582 then checkRangeFast_sound m5i_br_chk_859 (by omega) (by omega) else (if h : i < 16604 then checkRangeFast_sound m5i_br_chk_860 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_861 (by omega) (by omega))))
                  else
                    (if h : i < 16697 then (if h : i < 16649 then checkRangeFast_sound m5i_br_chk_862 (by omega) (by omega) else (if h : i < 16673 then checkRangeFast_sound m5i_br_chk_863 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_864 (by omega) (by omega))) else (if h : i < 16717 then checkRangeFast_sound m5i_br_chk_865 (by omega) (by omega) else (if h : i < 16739 then checkRangeFast_sound m5i_br_chk_866 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_867 (by omega) (by omega))))
                else
                  if h : i < 16869 then
                    (if h : i < 16819 then (if h : i < 16784 then checkRangeFast_sound m5i_br_chk_868 (by omega) (by omega) else (if h : i < 16807 then checkRangeFast_sound m5i_br_chk_869 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_870 (by omega) (by omega))) else (if h : i < 16839 then checkRangeFast_sound m5i_br_chk_871 (by omega) (by omega) else (if h : i < 16849 then checkRangeFast_sound m5i_br_chk_872 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_873 (by omega) (by omega))))
                  else
                    (if h : i < 16919 then (if h : i < 16883 then checkRangeFast_sound m5i_br_chk_874 (by omega) (by omega) else (if h : i < 16899 then checkRangeFast_sound m5i_br_chk_875 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_876 (by omega) (by omega))) else (if h : i < 16936 then checkRangeFast_sound m5i_br_chk_877 (by omega) (by omega) else (if h : i < 16950 then checkRangeFast_sound m5i_br_chk_878 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_879 (by omega) (by omega))))
              else
                if h : i < 17212 then
                  if h : i < 17099 then
                    (if h : i < 17032 then (if h : i < 16994 then checkRangeFast_sound m5i_br_chk_880 (by omega) (by omega) else (if h : i < 17009 then checkRangeFast_sound m5i_br_chk_881 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_882 (by omega) (by omega))) else (if h : i < 17056 then checkRangeFast_sound m5i_br_chk_883 (by omega) (by omega) else (if h : i < 17079 then checkRangeFast_sound m5i_br_chk_884 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_885 (by omega) (by omega))))
                  else
                    (if h : i < 17151 then (if h : i < 17118 then checkRangeFast_sound m5i_br_chk_886 (by omega) (by omega) else (if h : i < 17142 then checkRangeFast_sound m5i_br_chk_887 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_888 (by omega) (by omega))) else (if h : i < 17180 then checkRangeFast_sound m5i_br_chk_889 (by omega) (by omega) else (if h : i < 17201 then checkRangeFast_sound m5i_br_chk_890 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_891 (by omega) (by omega))))
                else
                  if h : i < 17335 then
                    (if h : i < 17275 then (if h : i < 17236 then checkRangeFast_sound m5i_br_chk_892 (by omega) (by omega) else (if h : i < 17252 then checkRangeFast_sound m5i_br_chk_893 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_894 (by omega) (by omega))) else (if h : i < 17293 then checkRangeFast_sound m5i_br_chk_895 (by omega) (by omega) else (if h : i < 17316 then checkRangeFast_sound m5i_br_chk_896 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_897 (by omega) (by omega))))
                  else
                    (if h : i < 17401 then (if h : i < 17357 then checkRangeFast_sound m5i_br_chk_898 (by omega) (by omega) else (if h : i < 17379 then checkRangeFast_sound m5i_br_chk_899 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_900 (by omega) (by omega))) else (if h : i < 17418 then checkRangeFast_sound m5i_br_chk_901 (by omega) (by omega) else (if h : i < 17441 then checkRangeFast_sound m5i_br_chk_902 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_903 (by omega) (by omega))))
            else
              if h : i < 17882 then
                if h : i < 17685 then
                  if h : i < 17587 then
                    (if h : i < 17520 then (if h : i < 17476 then checkRangeFast_sound m5i_br_chk_904 (by omega) (by omega) else (if h : i < 17498 then checkRangeFast_sound m5i_br_chk_905 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_906 (by omega) (by omega))) else (if h : i < 17544 then checkRangeFast_sound m5i_br_chk_907 (by omega) (by omega) else (if h : i < 17563 then checkRangeFast_sound m5i_br_chk_908 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_909 (by omega) (by omega))))
                  else
                    (if h : i < 17653 then (if h : i < 17609 then checkRangeFast_sound m5i_br_chk_910 (by omega) (by omega) else (if h : i < 17633 then checkRangeFast_sound m5i_br_chk_911 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_912 (by omega) (by omega))) else (if h : i < 17661 then checkRangeFast_sound m5i_br_chk_913 (by omega) (by omega) else (if h : i < 17677 then checkRangeFast_sound m5i_br_chk_914 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_915 (by omega) (by omega))))
                else
                  if h : i < 17779 then
                    (if h : i < 17734 then (if h : i < 17708 then checkRangeFast_sound m5i_br_chk_916 (by omega) (by omega) else (if h : i < 17726 then checkRangeFast_sound m5i_br_chk_917 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_918 (by omega) (by omega))) else (if h : i < 17751 then checkRangeFast_sound m5i_br_chk_919 (by omega) (by omega) else (if h : i < 17762 then checkRangeFast_sound m5i_br_chk_920 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_921 (by omega) (by omega))))
                  else
                    (if h : i < 17828 then (if h : i < 17787 then checkRangeFast_sound m5i_br_chk_922 (by omega) (by omega) else (if h : i < 17807 then checkRangeFast_sound m5i_br_chk_923 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_924 (by omega) (by omega))) else (if h : i < 17838 then checkRangeFast_sound m5i_br_chk_925 (by omega) (by omega) else (if h : i < 17861 then checkRangeFast_sound m5i_br_chk_926 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_927 (by omega) (by omega))))
              else
                if h : i < 18113 then
                  if h : i < 17979 then
                    (if h : i < 17929 then (if h : i < 17896 then checkRangeFast_sound m5i_br_chk_928 (by omega) (by omega) else (if h : i < 17913 then checkRangeFast_sound m5i_br_chk_929 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_930 (by omega) (by omega))) else (if h : i < 17938 then checkRangeFast_sound m5i_br_chk_931 (by omega) (by omega) else (if h : i < 17961 then checkRangeFast_sound m5i_br_chk_932 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_933 (by omega) (by omega))))
                  else
                    (if h : i < 18048 then (if h : i < 18003 then checkRangeFast_sound m5i_br_chk_934 (by omega) (by omega) else (if h : i < 18025 then checkRangeFast_sound m5i_br_chk_935 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_936 (by omega) (by omega))) else (if h : i < 18069 then checkRangeFast_sound m5i_br_chk_937 (by omega) (by omega) else (if h : i < 18090 then checkRangeFast_sound m5i_br_chk_938 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_939 (by omega) (by omega))))
                else
                  if h : i < 18239 then
                    (if h : i < 18173 then (if h : i < 18130 then checkRangeFast_sound m5i_br_chk_940 (by omega) (by omega) else (if h : i < 18149 then checkRangeFast_sound m5i_br_chk_941 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_942 (by omega) (by omega))) else (if h : i < 18196 then checkRangeFast_sound m5i_br_chk_943 (by omega) (by omega) else (if h : i < 18217 then checkRangeFast_sound m5i_br_chk_944 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_945 (by omega) (by omega))))
                  else
                    (if h : i < 18305 then (if h : i < 18261 then checkRangeFast_sound m5i_br_chk_946 (by omega) (by omega) else (if h : i < 18281 then checkRangeFast_sound m5i_br_chk_947 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_948 (by omega) (by omega))) else (if h : i < 18324 then checkRangeFast_sound m5i_br_chk_949 (by omega) (by omega) else (if h : i < 18336 then checkRangeFast_sound m5i_br_chk_950 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_951 (by omega) (by omega))))
        else
          if h : i < 20191 then
            if h : i < 19294 then
              if h : i < 18814 then
                if h : i < 18611 then
                  if h : i < 18476 then
                    (if h : i < 18408 then (if h : i < 18387 then checkRangeFast_sound m5i_br_chk_952 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_953 (by omega) (by omega)) else (if h : i < 18430 then checkRangeFast_sound m5i_br_chk_954 (by omega) (by omega) else (if h : i < 18453 then checkRangeFast_sound m5i_br_chk_955 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_956 (by omega) (by omega))))
                  else
                    (if h : i < 18544 then (if h : i < 18496 then checkRangeFast_sound m5i_br_chk_957 (by omega) (by omega) else (if h : i < 18520 then checkRangeFast_sound m5i_br_chk_958 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_959 (by omega) (by omega))) else (if h : i < 18566 then checkRangeFast_sound m5i_br_chk_960 (by omega) (by omega) else (if h : i < 18588 then checkRangeFast_sound m5i_br_chk_961 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_962 (by omega) (by omega))))
                else
                  if h : i < 18703 then
                    (if h : i < 18653 then (if h : i < 18623 then checkRangeFast_sound m5i_br_chk_963 (by omega) (by omega) else (if h : i < 18640 then checkRangeFast_sound m5i_br_chk_964 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_965 (by omega) (by omega))) else (if h : i < 18672 then checkRangeFast_sound m5i_br_chk_966 (by omega) (by omega) else (if h : i < 18686 then checkRangeFast_sound m5i_br_chk_967 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_968 (by omega) (by omega))))
                  else
                    (if h : i < 18754 then (if h : i < 18721 then checkRangeFast_sound m5i_br_chk_969 (by omega) (by omega) else (if h : i < 18739 then checkRangeFast_sound m5i_br_chk_970 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_971 (by omega) (by omega))) else (if h : i < 18775 then checkRangeFast_sound m5i_br_chk_972 (by omega) (by omega) else (if h : i < 18799 then checkRangeFast_sound m5i_br_chk_973 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_974 (by omega) (by omega))))
              else
                if h : i < 19057 then
                  if h : i < 18947 then
                    (if h : i < 18884 then (if h : i < 18837 then checkRangeFast_sound m5i_br_chk_975 (by omega) (by omega) else (if h : i < 18861 then checkRangeFast_sound m5i_br_chk_976 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_977 (by omega) (by omega))) else (if h : i < 18904 then checkRangeFast_sound m5i_br_chk_978 (by omega) (by omega) else (if h : i < 18923 then checkRangeFast_sound m5i_br_chk_979 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_980 (by omega) (by omega))))
                  else
                    (if h : i < 19006 then (if h : i < 18956 then checkRangeFast_sound m5i_br_chk_981 (by omega) (by omega) else (if h : i < 18985 then checkRangeFast_sound m5i_br_chk_982 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_983 (by omega) (by omega))) else (if h : i < 19017 then checkRangeFast_sound m5i_br_chk_984 (by omega) (by omega) else (if h : i < 19041 then checkRangeFast_sound m5i_br_chk_985 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_986 (by omega) (by omega))))
                else
                  if h : i < 19184 then
                    (if h : i < 19121 then (if h : i < 19080 then checkRangeFast_sound m5i_br_chk_987 (by omega) (by omega) else (if h : i < 19098 then checkRangeFast_sound m5i_br_chk_988 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_989 (by omega) (by omega))) else (if h : i < 19140 then checkRangeFast_sound m5i_br_chk_990 (by omega) (by omega) else (if h : i < 19162 then checkRangeFast_sound m5i_br_chk_991 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_992 (by omega) (by omega))))
                  else
                    (if h : i < 19246 then (if h : i < 19206 then checkRangeFast_sound m5i_br_chk_993 (by omega) (by omega) else (if h : i < 19223 then checkRangeFast_sound m5i_br_chk_994 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_995 (by omega) (by omega))) else (if h : i < 19257 then checkRangeFast_sound m5i_br_chk_996 (by omega) (by omega) else (if h : i < 19280 then checkRangeFast_sound m5i_br_chk_997 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_998 (by omega) (by omega))))
            else
              if h : i < 19710 then
                if h : i < 19526 then
                  if h : i < 19429 then
                    (if h : i < 19360 then (if h : i < 19316 then checkRangeFast_sound m5i_br_chk_999 (by omega) (by omega) else (if h : i < 19337 then checkRangeFast_sound m5i_br_chk_1000 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1001 (by omega) (by omega))) else (if h : i < 19384 then checkRangeFast_sound m5i_br_chk_1002 (by omega) (by omega) else (if h : i < 19407 then checkRangeFast_sound m5i_br_chk_1003 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1004 (by omega) (by omega))))
                  else
                    (if h : i < 19477 then (if h : i < 19452 then checkRangeFast_sound m5i_br_chk_1005 (by omega) (by omega) else (if h : i < 19462 then checkRangeFast_sound m5i_br_chk_1006 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1007 (by omega) (by omega))) else (if h : i < 19486 then checkRangeFast_sound m5i_br_chk_1008 (by omega) (by omega) else (if h : i < 19506 then checkRangeFast_sound m5i_br_chk_1009 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1010 (by omega) (by omega))))
                else
                  if h : i < 19606 then
                    (if h : i < 19564 then (if h : i < 19536 then checkRangeFast_sound m5i_br_chk_1011 (by omega) (by omega) else (if h : i < 19549 then checkRangeFast_sound m5i_br_chk_1012 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1013 (by omega) (by omega))) else (if h : i < 19580 then checkRangeFast_sound m5i_br_chk_1014 (by omega) (by omega) else (if h : i < 19589 then checkRangeFast_sound m5i_br_chk_1015 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1016 (by omega) (by omega))))
                  else
                    (if h : i < 19661 then (if h : i < 19626 then checkRangeFast_sound m5i_br_chk_1017 (by omega) (by omega) else (if h : i < 19639 then checkRangeFast_sound m5i_br_chk_1018 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1019 (by omega) (by omega))) else (if h : i < 19677 then checkRangeFast_sound m5i_br_chk_1020 (by omega) (by omega) else (if h : i < 19697 then checkRangeFast_sound m5i_br_chk_1021 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1022 (by omega) (by omega))))
              else
                if h : i < 19945 then
                  if h : i < 19816 then
                    (if h : i < 19746 then (if h : i < 19722 then checkRangeFast_sound m5i_br_chk_1023 (by omega) (by omega) else (if h : i < 19738 then checkRangeFast_sound m5i_br_chk_1024 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1025 (by omega) (by omega))) else (if h : i < 19768 then checkRangeFast_sound m5i_br_chk_1026 (by omega) (by omega) else (if h : i < 19792 then checkRangeFast_sound m5i_br_chk_1027 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1028 (by omega) (by omega))))
                  else
                    (if h : i < 19880 then (if h : i < 19840 then checkRangeFast_sound m5i_br_chk_1029 (by omega) (by omega) else (if h : i < 19860 then checkRangeFast_sound m5i_br_chk_1030 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1031 (by omega) (by omega))) else (if h : i < 19903 then checkRangeFast_sound m5i_br_chk_1032 (by omega) (by omega) else (if h : i < 19925 then checkRangeFast_sound m5i_br_chk_1033 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1034 (by omega) (by omega))))
                else
                  if h : i < 20076 then
                    (if h : i < 20007 then (if h : i < 19965 then checkRangeFast_sound m5i_br_chk_1035 (by omega) (by omega) else (if h : i < 19988 then checkRangeFast_sound m5i_br_chk_1036 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1037 (by omega) (by omega))) else (if h : i < 20029 then checkRangeFast_sound m5i_br_chk_1038 (by omega) (by omega) else (if h : i < 20053 then checkRangeFast_sound m5i_br_chk_1039 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1040 (by omega) (by omega))))
                  else
                    (if h : i < 20138 then (if h : i < 20098 then checkRangeFast_sound m5i_br_chk_1041 (by omega) (by omega) else (if h : i < 20120 then checkRangeFast_sound m5i_br_chk_1042 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1043 (by omega) (by omega))) else (if h : i < 20141 then checkRangeFast_sound m5i_br_chk_1044 (by omega) (by omega) else (if h : i < 20167 then checkRangeFast_sound m5i_br_chk_1045 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1046 (by omega) (by omega))))
          else
            if h : i < 21121 then
              if h : i < 20642 then
                if h : i < 20429 then
                  if h : i < 20314 then
                    (if h : i < 20252 then (if h : i < 20212 then checkRangeFast_sound m5i_br_chk_1047 (by omega) (by omega) else (if h : i < 20233 then checkRangeFast_sound m5i_br_chk_1048 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1049 (by omega) (by omega))) else (if h : i < 20276 then checkRangeFast_sound m5i_br_chk_1050 (by omega) (by omega) else (if h : i < 20297 then checkRangeFast_sound m5i_br_chk_1051 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1052 (by omega) (by omega))))
                  else
                    (if h : i < 20376 then (if h : i < 20333 then checkRangeFast_sound m5i_br_chk_1053 (by omega) (by omega) else (if h : i < 20354 then checkRangeFast_sound m5i_br_chk_1054 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1055 (by omega) (by omega))) else (if h : i < 20398 then checkRangeFast_sound m5i_br_chk_1056 (by omega) (by omega) else (if h : i < 20417 then checkRangeFast_sound m5i_br_chk_1057 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1058 (by omega) (by omega))))
                else
                  if h : i < 20528 then
                    (if h : i < 20479 then (if h : i < 20449 then checkRangeFast_sound m5i_br_chk_1059 (by omega) (by omega) else (if h : i < 20459 then checkRangeFast_sound m5i_br_chk_1060 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1061 (by omega) (by omega))) else (if h : i < 20493 then checkRangeFast_sound m5i_br_chk_1062 (by omega) (by omega) else (if h : i < 20509 then checkRangeFast_sound m5i_br_chk_1063 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1064 (by omega) (by omega))))
                  else
                    (if h : i < 20580 then (if h : i < 20546 then checkRangeFast_sound m5i_br_chk_1065 (by omega) (by omega) else (if h : i < 20559 then checkRangeFast_sound m5i_br_chk_1066 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1067 (by omega) (by omega))) else (if h : i < 20604 then checkRangeFast_sound m5i_br_chk_1068 (by omega) (by omega) else (if h : i < 20619 then checkRangeFast_sound m5i_br_chk_1069 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1070 (by omega) (by omega))))
              else
                if h : i < 20882 then
                  if h : i < 20761 then
                    (if h : i < 20709 then (if h : i < 20666 then checkRangeFast_sound m5i_br_chk_1071 (by omega) (by omega) else (if h : i < 20689 then checkRangeFast_sound m5i_br_chk_1072 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1073 (by omega) (by omega))) else (if h : i < 20728 then checkRangeFast_sound m5i_br_chk_1074 (by omega) (by omega) else (if h : i < 20752 then checkRangeFast_sound m5i_br_chk_1075 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1076 (by omega) (by omega))))
                  else
                    (if h : i < 20820 then (if h : i < 20790 then checkRangeFast_sound m5i_br_chk_1077 (by omega) (by omega) else (if h : i < 20810 then checkRangeFast_sound m5i_br_chk_1078 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1079 (by omega) (by omega))) else (if h : i < 20844 then checkRangeFast_sound m5i_br_chk_1080 (by omega) (by omega) else (if h : i < 20860 then checkRangeFast_sound m5i_br_chk_1081 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1082 (by omega) (by omega))))
                else
                  if h : i < 21000 then
                    (if h : i < 20935 then (if h : i < 20901 then checkRangeFast_sound m5i_br_chk_1083 (by omega) (by omega) else (if h : i < 20911 then checkRangeFast_sound m5i_br_chk_1084 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1085 (by omega) (by omega))) else (if h : i < 20959 then checkRangeFast_sound m5i_br_chk_1086 (by omega) (by omega) else (if h : i < 20982 then checkRangeFast_sound m5i_br_chk_1087 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1088 (by omega) (by omega))))
                  else
                    (if h : i < 21059 then (if h : i < 21024 then checkRangeFast_sound m5i_br_chk_1089 (by omega) (by omega) else (if h : i < 21043 then checkRangeFast_sound m5i_br_chk_1090 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1091 (by omega) (by omega))) else (if h : i < 21083 then checkRangeFast_sound m5i_br_chk_1092 (by omega) (by omega) else (if h : i < 21099 then checkRangeFast_sound m5i_br_chk_1093 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1094 (by omega) (by omega))))
            else
              if h : i < 21527 then
                if h : i < 21341 then
                  if h : i < 21257 then
                    (if h : i < 21189 then (if h : i < 21141 then checkRangeFast_sound m5i_br_chk_1095 (by omega) (by omega) else (if h : i < 21165 then checkRangeFast_sound m5i_br_chk_1096 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1097 (by omega) (by omega))) else (if h : i < 21212 then checkRangeFast_sound m5i_br_chk_1098 (by omega) (by omega) else (if h : i < 21234 then checkRangeFast_sound m5i_br_chk_1099 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1100 (by omega) (by omega))))
                  else
                    (if h : i < 21291 then (if h : i < 21267 then checkRangeFast_sound m5i_br_chk_1101 (by omega) (by omega) else (if h : i < 21282 then checkRangeFast_sound m5i_br_chk_1102 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1103 (by omega) (by omega))) else (if h : i < 21311 then checkRangeFast_sound m5i_br_chk_1104 (by omega) (by omega) else (if h : i < 21331 then checkRangeFast_sound m5i_br_chk_1105 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1106 (by omega) (by omega))))
                else
                  if h : i < 21431 then
                    (if h : i < 21385 then (if h : i < 21354 then checkRangeFast_sound m5i_br_chk_1107 (by omega) (by omega) else (if h : i < 21369 then checkRangeFast_sound m5i_br_chk_1108 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1109 (by omega) (by omega))) else (if h : i < 21394 then checkRangeFast_sound m5i_br_chk_1110 (by omega) (by omega) else (if h : i < 21411 then checkRangeFast_sound m5i_br_chk_1111 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1112 (by omega) (by omega))))
                  else
                    (if h : i < 21482 then (if h : i < 21444 then checkRangeFast_sound m5i_br_chk_1113 (by omega) (by omega) else (if h : i < 21466 then checkRangeFast_sound m5i_br_chk_1114 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1115 (by omega) (by omega))) else (if h : i < 21502 then checkRangeFast_sound m5i_br_chk_1116 (by omega) (by omega) else (if h : i < 21515 then checkRangeFast_sound m5i_br_chk_1117 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1118 (by omega) (by omega))))
              else
                if h : i < 21770 then
                  if h : i < 21641 then
                    (if h : i < 21573 then (if h : i < 21543 then checkRangeFast_sound m5i_br_chk_1119 (by omega) (by omega) else (if h : i < 21551 then checkRangeFast_sound m5i_br_chk_1120 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1121 (by omega) (by omega))) else (if h : i < 21597 then checkRangeFast_sound m5i_br_chk_1122 (by omega) (by omega) else (if h : i < 21620 then checkRangeFast_sound m5i_br_chk_1123 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1124 (by omega) (by omega))))
                  else
                    (if h : i < 21708 then (if h : i < 21664 then checkRangeFast_sound m5i_br_chk_1125 (by omega) (by omega) else (if h : i < 21685 then checkRangeFast_sound m5i_br_chk_1126 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1127 (by omega) (by omega))) else (if h : i < 21730 then checkRangeFast_sound m5i_br_chk_1128 (by omega) (by omega) else (if h : i < 21750 then checkRangeFast_sound m5i_br_chk_1129 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1130 (by omega) (by omega))))
                else
                  if h : i < 21895 then
                    (if h : i < 21833 then (if h : i < 21793 then checkRangeFast_sound m5i_br_chk_1131 (by omega) (by omega) else (if h : i < 21812 then checkRangeFast_sound m5i_br_chk_1132 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1133 (by omega) (by omega))) else (if h : i < 21854 then checkRangeFast_sound m5i_br_chk_1134 (by omega) (by omega) else (if h : i < 21871 then checkRangeFast_sound m5i_br_chk_1135 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1136 (by omega) (by omega))))
                  else
                    (if h : i < 21946 then (if h : i < 21919 then checkRangeFast_sound m5i_br_chk_1137 (by omega) (by omega) else (if h : i < 21937 then checkRangeFast_sound m5i_br_chk_1138 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1139 (by omega) (by omega))) else (if h : i < 21972 then checkRangeFast_sound m5i_br_chk_1140 (by omega) (by omega) else (if h : i < 21996 then checkRangeFast_sound m5i_br_chk_1141 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1142 (by omega) (by omega))))
      else
        if h : i < 25606 then
          if h : i < 23801 then
            if h : i < 22921 then
              if h : i < 22447 then
                if h : i < 22234 then
                  if h : i < 22119 then
                    (if h : i < 22057 then (if h : i < 22038 then checkRangeFast_sound m5i_br_chk_1143 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1144 (by omega) (by omega)) else (if h : i < 22081 then checkRangeFast_sound m5i_br_chk_1145 (by omega) (by omega) else (if h : i < 22102 then checkRangeFast_sound m5i_br_chk_1146 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1147 (by omega) (by omega))))
                  else
                    (if h : i < 22181 then (if h : i < 22137 then checkRangeFast_sound m5i_br_chk_1148 (by omega) (by omega) else (if h : i < 22159 then checkRangeFast_sound m5i_br_chk_1149 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1150 (by omega) (by omega))) else (if h : i < 22203 then checkRangeFast_sound m5i_br_chk_1151 (by omega) (by omega) else (if h : i < 22222 then checkRangeFast_sound m5i_br_chk_1152 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1153 (by omega) (by omega))))
                else
                  if h : i < 22331 then
                    (if h : i < 22282 then (if h : i < 22254 then checkRangeFast_sound m5i_br_chk_1154 (by omega) (by omega) else (if h : i < 22263 then checkRangeFast_sound m5i_br_chk_1155 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1156 (by omega) (by omega))) else (if h : i < 22296 then checkRangeFast_sound m5i_br_chk_1157 (by omega) (by omega) else (if h : i < 22313 then checkRangeFast_sound m5i_br_chk_1158 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1159 (by omega) (by omega))))
                  else
                    (if h : i < 22385 then (if h : i < 22349 then checkRangeFast_sound m5i_br_chk_1160 (by omega) (by omega) else (if h : i < 22363 then checkRangeFast_sound m5i_br_chk_1161 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1162 (by omega) (by omega))) else (if h : i < 22409 then checkRangeFast_sound m5i_br_chk_1163 (by omega) (by omega) else (if h : i < 22424 then checkRangeFast_sound m5i_br_chk_1164 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1165 (by omega) (by omega))))
              else
                if h : i < 22687 then
                  if h : i < 22566 then
                    (if h : i < 22514 then (if h : i < 22471 then checkRangeFast_sound m5i_br_chk_1166 (by omega) (by omega) else (if h : i < 22494 then checkRangeFast_sound m5i_br_chk_1167 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1168 (by omega) (by omega))) else (if h : i < 22533 then checkRangeFast_sound m5i_br_chk_1169 (by omega) (by omega) else (if h : i < 22557 then checkRangeFast_sound m5i_br_chk_1170 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1171 (by omega) (by omega))))
                  else
                    (if h : i < 22625 then (if h : i < 22594 then checkRangeFast_sound m5i_br_chk_1172 (by omega) (by omega) else (if h : i < 22615 then checkRangeFast_sound m5i_br_chk_1173 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1174 (by omega) (by omega))) else (if h : i < 22649 then checkRangeFast_sound m5i_br_chk_1175 (by omega) (by omega) else (if h : i < 22665 then checkRangeFast_sound m5i_br_chk_1176 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1177 (by omega) (by omega))))
                else
                  if h : i < 22798 then
                    (if h : i < 22740 then (if h : i < 22706 then checkRangeFast_sound m5i_br_chk_1178 (by omega) (by omega) else (if h : i < 22716 then checkRangeFast_sound m5i_br_chk_1179 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1180 (by omega) (by omega))) else (if h : i < 22763 then checkRangeFast_sound m5i_br_chk_1181 (by omega) (by omega) else (if h : i < 22775 then checkRangeFast_sound m5i_br_chk_1182 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1183 (by omega) (by omega))))
                  else
                    (if h : i < 22860 then (if h : i < 22822 then checkRangeFast_sound m5i_br_chk_1184 (by omega) (by omega) else (if h : i < 22837 then checkRangeFast_sound m5i_br_chk_1185 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1186 (by omega) (by omega))) else (if h : i < 22883 then checkRangeFast_sound m5i_br_chk_1187 (by omega) (by omega) else (if h : i < 22899 then checkRangeFast_sound m5i_br_chk_1188 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1189 (by omega) (by omega))))
            else
              if h : i < 23322 then
                if h : i < 23141 then
                  if h : i < 23057 then
                    (if h : i < 22989 then (if h : i < 22942 then checkRangeFast_sound m5i_br_chk_1190 (by omega) (by omega) else (if h : i < 22966 then checkRangeFast_sound m5i_br_chk_1191 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1192 (by omega) (by omega))) else (if h : i < 23013 then checkRangeFast_sound m5i_br_chk_1193 (by omega) (by omega) else (if h : i < 23035 then checkRangeFast_sound m5i_br_chk_1194 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1195 (by omega) (by omega))))
                  else
                    (if h : i < 23094 then (if h : i < 23070 then checkRangeFast_sound m5i_br_chk_1196 (by omega) (by omega) else (if h : i < 23083 then checkRangeFast_sound m5i_br_chk_1197 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1198 (by omega) (by omega))) else (if h : i < 23102 then checkRangeFast_sound m5i_br_chk_1199 (by omega) (by omega) else (if h : i < 23126 then checkRangeFast_sound m5i_br_chk_1200 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1201 (by omega) (by omega))))
                else
                  if h : i < 23222 then
                    (if h : i < 23177 then (if h : i < 23149 then checkRangeFast_sound m5i_br_chk_1202 (by omega) (by omega) else (if h : i < 23166 then checkRangeFast_sound m5i_br_chk_1203 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1204 (by omega) (by omega))) else (if h : i < 23194 then checkRangeFast_sound m5i_br_chk_1205 (by omega) (by omega) else (if h : i < 23202 then checkRangeFast_sound m5i_br_chk_1206 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1207 (by omega) (by omega))))
                  else
                    (if h : i < 23274 then (if h : i < 23241 then checkRangeFast_sound m5i_br_chk_1208 (by omega) (by omega) else (if h : i < 23251 then checkRangeFast_sound m5i_br_chk_1209 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1210 (by omega) (by omega))) else (if h : i < 23288 then checkRangeFast_sound m5i_br_chk_1211 (by omega) (by omega) else (if h : i < 23308 then checkRangeFast_sound m5i_br_chk_1212 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1213 (by omega) (by omega))))
              else
                if h : i < 23555 then
                  if h : i < 23434 then
                    (if h : i < 23370 then (if h : i < 23334 then checkRangeFast_sound m5i_br_chk_1214 (by omega) (by omega) else (if h : i < 23349 then checkRangeFast_sound m5i_br_chk_1215 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1216 (by omega) (by omega))) else (if h : i < 23393 then checkRangeFast_sound m5i_br_chk_1217 (by omega) (by omega) else (if h : i < 23410 then checkRangeFast_sound m5i_br_chk_1218 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1219 (by omega) (by omega))))
                  else
                    (if h : i < 23490 then (if h : i < 23453 then checkRangeFast_sound m5i_br_chk_1220 (by omega) (by omega) else (if h : i < 23470 then checkRangeFast_sound m5i_br_chk_1221 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1222 (by omega) (by omega))) else (if h : i < 23513 then checkRangeFast_sound m5i_br_chk_1223 (by omega) (by omega) else (if h : i < 23535 then checkRangeFast_sound m5i_br_chk_1224 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1225 (by omega) (by omega))))
                else
                  if h : i < 23685 then
                    (if h : i < 23617 then (if h : i < 23575 then checkRangeFast_sound m5i_br_chk_1226 (by omega) (by omega) else (if h : i < 23598 then checkRangeFast_sound m5i_br_chk_1227 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1228 (by omega) (by omega))) else (if h : i < 23638 then checkRangeFast_sound m5i_br_chk_1229 (by omega) (by omega) else (if h : i < 23662 then checkRangeFast_sound m5i_br_chk_1230 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1231 (by omega) (by omega))))
                  else
                    (if h : i < 23748 then (if h : i < 23707 then checkRangeFast_sound m5i_br_chk_1232 (by omega) (by omega) else (if h : i < 23730 then checkRangeFast_sound m5i_br_chk_1233 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1234 (by omega) (by omega))) else (if h : i < 23751 then checkRangeFast_sound m5i_br_chk_1235 (by omega) (by omega) else (if h : i < 23777 then checkRangeFast_sound m5i_br_chk_1236 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1237 (by omega) (by omega))))
          else
            if h : i < 24726 then
              if h : i < 24247 then
                if h : i < 24038 then
                  if h : i < 23909 then
                    (if h : i < 23843 then (if h : i < 23822 then checkRangeFast_sound m5i_br_chk_1238 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1239 (by omega) (by omega)) else (if h : i < 23866 then checkRangeFast_sound m5i_br_chk_1240 (by omega) (by omega) else (if h : i < 23889 then checkRangeFast_sound m5i_br_chk_1241 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1242 (by omega) (by omega))))
                  else
                    (if h : i < 23979 then (if h : i < 23932 then checkRangeFast_sound m5i_br_chk_1243 (by omega) (by omega) else (if h : i < 23956 then checkRangeFast_sound m5i_br_chk_1244 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1245 (by omega) (by omega))) else (if h : i < 24003 then checkRangeFast_sound m5i_br_chk_1246 (by omega) (by omega) else (if h : i < 24026 then checkRangeFast_sound m5i_br_chk_1247 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1248 (by omega) (by omega))))
                else
                  if h : i < 24134 then
                    (if h : i < 24082 then (if h : i < 24055 then checkRangeFast_sound m5i_br_chk_1249 (by omega) (by omega) else (if h : i < 24067 then checkRangeFast_sound m5i_br_chk_1250 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1251 (by omega) (by omega))) else (if h : i < 24095 then checkRangeFast_sound m5i_br_chk_1252 (by omega) (by omega) else (if h : i < 24117 then checkRangeFast_sound m5i_br_chk_1253 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1254 (by omega) (by omega))))
                  else
                    (if h : i < 24181 then (if h : i < 24149 then checkRangeFast_sound m5i_br_chk_1255 (by omega) (by omega) else (if h : i < 24165 then checkRangeFast_sound m5i_br_chk_1256 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1257 (by omega) (by omega))) else (if h : i < 24203 then checkRangeFast_sound m5i_br_chk_1258 (by omega) (by omega) else (if h : i < 24223 then checkRangeFast_sound m5i_br_chk_1259 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1260 (by omega) (by omega))))
              else
                if h : i < 24492 then
                  if h : i < 24371 then
                    (if h : i < 24309 then (if h : i < 24267 then checkRangeFast_sound m5i_br_chk_1261 (by omega) (by omega) else (if h : i < 24289 then checkRangeFast_sound m5i_br_chk_1262 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1263 (by omega) (by omega))) else (if h : i < 24333 then checkRangeFast_sound m5i_br_chk_1264 (by omega) (by omega) else (if h : i < 24355 then checkRangeFast_sound m5i_br_chk_1265 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1266 (by omega) (by omega))))
                  else
                    (if h : i < 24430 then (if h : i < 24399 then checkRangeFast_sound m5i_br_chk_1267 (by omega) (by omega) else (if h : i < 24420 then checkRangeFast_sound m5i_br_chk_1268 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1269 (by omega) (by omega))) else (if h : i < 24454 then checkRangeFast_sound m5i_br_chk_1270 (by omega) (by omega) else (if h : i < 24470 then checkRangeFast_sound m5i_br_chk_1271 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1272 (by omega) (by omega))))
                else
                  if h : i < 24603 then
                    (if h : i < 24545 then (if h : i < 24510 then checkRangeFast_sound m5i_br_chk_1273 (by omega) (by omega) else (if h : i < 24521 then checkRangeFast_sound m5i_br_chk_1274 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1275 (by omega) (by omega))) else (if h : i < 24568 then checkRangeFast_sound m5i_br_chk_1276 (by omega) (by omega) else (if h : i < 24580 then checkRangeFast_sound m5i_br_chk_1277 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1278 (by omega) (by omega))))
                  else
                    (if h : i < 24665 then (if h : i < 24627 then checkRangeFast_sound m5i_br_chk_1279 (by omega) (by omega) else (if h : i < 24642 then checkRangeFast_sound m5i_br_chk_1280 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1281 (by omega) (by omega))) else (if h : i < 24688 then checkRangeFast_sound m5i_br_chk_1282 (by omega) (by omega) else (if h : i < 24704 then checkRangeFast_sound m5i_br_chk_1283 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1284 (by omega) (by omega))))
            else
              if h : i < 25118 then
                if h : i < 24946 then
                  if h : i < 24862 then
                    (if h : i < 24793 then (if h : i < 24747 then checkRangeFast_sound m5i_br_chk_1285 (by omega) (by omega) else (if h : i < 24771 then checkRangeFast_sound m5i_br_chk_1286 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1287 (by omega) (by omega))) else (if h : i < 24816 then checkRangeFast_sound m5i_br_chk_1288 (by omega) (by omega) else (if h : i < 24840 then checkRangeFast_sound m5i_br_chk_1289 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1290 (by omega) (by omega))))
                  else
                    (if h : i < 24899 then (if h : i < 24875 then checkRangeFast_sound m5i_br_chk_1291 (by omega) (by omega) else (if h : i < 24888 then checkRangeFast_sound m5i_br_chk_1292 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1293 (by omega) (by omega))) else (if h : i < 24907 then checkRangeFast_sound m5i_br_chk_1294 (by omega) (by omega) else (if h : i < 24931 then checkRangeFast_sound m5i_br_chk_1295 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1296 (by omega) (by omega))))
                else
                  if h : i < 25025 then
                    (if h : i < 24982 then (if h : i < 24954 then checkRangeFast_sound m5i_br_chk_1297 (by omega) (by omega) else (if h : i < 24971 then checkRangeFast_sound m5i_br_chk_1298 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1299 (by omega) (by omega))) else (if h : i < 24998 then checkRangeFast_sound m5i_br_chk_1300 (by omega) (by omega) else (if h : i < 25006 then checkRangeFast_sound m5i_br_chk_1301 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1302 (by omega) (by omega))))
                  else
                    (if h : i < 25077 then (if h : i < 25044 then checkRangeFast_sound m5i_br_chk_1303 (by omega) (by omega) else (if h : i < 25055 then checkRangeFast_sound m5i_br_chk_1304 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1305 (by omega) (by omega))) else (if h : i < 25090 then checkRangeFast_sound m5i_br_chk_1306 (by omega) (by omega) else (if h : i < 25108 then checkRangeFast_sound m5i_br_chk_1307 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1308 (by omega) (by omega))))
              else
                if h : i < 25350 then
                  if h : i < 25226 then
                    (if h : i < 25157 then (if h : i < 25134 then checkRangeFast_sound m5i_br_chk_1309 (by omega) (by omega) else (if h : i < 25149 then checkRangeFast_sound m5i_br_chk_1310 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1311 (by omega) (by omega))) else (if h : i < 25180 then checkRangeFast_sound m5i_br_chk_1312 (by omega) (by omega) else (if h : i < 25203 then checkRangeFast_sound m5i_br_chk_1313 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1314 (by omega) (by omega))))
                  else
                    (if h : i < 25289 then (if h : i < 25244 then checkRangeFast_sound m5i_br_chk_1315 (by omega) (by omega) else (if h : i < 25267 then checkRangeFast_sound m5i_br_chk_1316 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1317 (by omega) (by omega))) else (if h : i < 25310 then checkRangeFast_sound m5i_br_chk_1318 (by omega) (by omega) else (if h : i < 25333 then checkRangeFast_sound m5i_br_chk_1319 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1320 (by omega) (by omega))))
                else
                  if h : i < 25481 then
                    (if h : i < 25414 then (if h : i < 25370 then checkRangeFast_sound m5i_br_chk_1321 (by omega) (by omega) else (if h : i < 25393 then checkRangeFast_sound m5i_br_chk_1322 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1323 (by omega) (by omega))) else (if h : i < 25436 then checkRangeFast_sound m5i_br_chk_1324 (by omega) (by omega) else (if h : i < 25459 then checkRangeFast_sound m5i_br_chk_1325 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1326 (by omega) (by omega))))
                  else
                    (if h : i < 25547 then (if h : i < 25505 then checkRangeFast_sound m5i_br_chk_1327 (by omega) (by omega) else (if h : i < 25529 then checkRangeFast_sound m5i_br_chk_1328 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1329 (by omega) (by omega))) else (if h : i < 25556 then checkRangeFast_sound m5i_br_chk_1330 (by omega) (by omega) else (if h : i < 25582 then checkRangeFast_sound m5i_br_chk_1331 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1332 (by omega) (by omega))))
        else
          if h : i < 27358 then
            if h : i < 26500 then
              if h : i < 26042 then
                if h : i < 25842 then
                  if h : i < 25714 then
                    (if h : i < 25648 then (if h : i < 25627 then checkRangeFast_sound m5i_br_chk_1333 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1334 (by omega) (by omega)) else (if h : i < 25670 then checkRangeFast_sound m5i_br_chk_1335 (by omega) (by omega) else (if h : i < 25694 then checkRangeFast_sound m5i_br_chk_1336 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1337 (by omega) (by omega))))
                  else
                    (if h : i < 25783 then (if h : i < 25737 then checkRangeFast_sound m5i_br_chk_1338 (by omega) (by omega) else (if h : i < 25761 then checkRangeFast_sound m5i_br_chk_1339 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1340 (by omega) (by omega))) else (if h : i < 25806 then checkRangeFast_sound m5i_br_chk_1341 (by omega) (by omega) else (if h : i < 25830 then checkRangeFast_sound m5i_br_chk_1342 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1343 (by omega) (by omega))))
                else
                  if h : i < 25933 then
                    (if h : i < 25885 then (if h : i < 25858 then checkRangeFast_sound m5i_br_chk_1344 (by omega) (by omega) else (if h : i < 25871 then checkRangeFast_sound m5i_br_chk_1345 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1346 (by omega) (by omega))) else (if h : i < 25898 then checkRangeFast_sound m5i_br_chk_1347 (by omega) (by omega) else (if h : i < 25913 then checkRangeFast_sound m5i_br_chk_1348 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1349 (by omega) (by omega))))
                  else
                    (if h : i < 25974 then (if h : i < 25950 then checkRangeFast_sound m5i_br_chk_1350 (by omega) (by omega) else (if h : i < 25963 then checkRangeFast_sound m5i_br_chk_1351 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1352 (by omega) (by omega))) else (if h : i < 25995 then checkRangeFast_sound m5i_br_chk_1353 (by omega) (by omega) else (if h : i < 26019 then checkRangeFast_sound m5i_br_chk_1354 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1355 (by omega) (by omega))))
              else
                if h : i < 26275 then
                  if h : i < 26172 then
                    (if h : i < 26104 then (if h : i < 26062 then checkRangeFast_sound m5i_br_chk_1356 (by omega) (by omega) else (if h : i < 26085 then checkRangeFast_sound m5i_br_chk_1357 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1358 (by omega) (by omega))) else (if h : i < 26128 then checkRangeFast_sound m5i_br_chk_1359 (by omega) (by omega) else (if h : i < 26149 then checkRangeFast_sound m5i_br_chk_1360 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1361 (by omega) (by omega))))
                  else
                    (if h : i < 26225 then (if h : i < 26176 then checkRangeFast_sound m5i_br_chk_1362 (by omega) (by omega) else (if h : i < 26204 then checkRangeFast_sound m5i_br_chk_1363 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1364 (by omega) (by omega))) else (if h : i < 26234 then checkRangeFast_sound m5i_br_chk_1365 (by omega) (by omega) else (if h : i < 26258 then checkRangeFast_sound m5i_br_chk_1366 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1367 (by omega) (by omega))))
                else
                  if h : i < 26385 then
                    (if h : i < 26326 then (if h : i < 26297 then checkRangeFast_sound m5i_br_chk_1368 (by omega) (by omega) else (if h : i < 26315 then checkRangeFast_sound m5i_br_chk_1369 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1370 (by omega) (by omega))) else (if h : i < 26349 then checkRangeFast_sound m5i_br_chk_1371 (by omega) (by omega) else (if h : i < 26373 then checkRangeFast_sound m5i_br_chk_1372 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1373 (by omega) (by omega))))
                  else
                    (if h : i < 26446 then (if h : i < 26408 then checkRangeFast_sound m5i_br_chk_1374 (by omega) (by omega) else (if h : i < 26431 then checkRangeFast_sound m5i_br_chk_1375 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1376 (by omega) (by omega))) else (if h : i < 26466 then checkRangeFast_sound m5i_br_chk_1377 (by omega) (by omega) else (if h : i < 26477 then checkRangeFast_sound m5i_br_chk_1378 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1379 (by omega) (by omega))))
            else
              if h : i < 26893 then
                if h : i < 26721 then
                  if h : i < 26625 then
                    (if h : i < 26553 then (if h : i < 26512 then checkRangeFast_sound m5i_br_chk_1380 (by omega) (by omega) else (if h : i < 26535 then checkRangeFast_sound m5i_br_chk_1381 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1382 (by omega) (by omega))) else (if h : i < 26577 then checkRangeFast_sound m5i_br_chk_1383 (by omega) (by omega) else (if h : i < 26601 then checkRangeFast_sound m5i_br_chk_1384 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1385 (by omega) (by omega))))
                  else
                    (if h : i < 26681 then (if h : i < 26648 then checkRangeFast_sound m5i_br_chk_1386 (by omega) (by omega) else (if h : i < 26670 then checkRangeFast_sound m5i_br_chk_1387 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1388 (by omega) (by omega))) else (if h : i < 26695 then checkRangeFast_sound m5i_br_chk_1389 (by omega) (by omega) else (if h : i < 26705 then checkRangeFast_sound m5i_br_chk_1390 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1391 (by omega) (by omega))))
                else
                  if h : i < 26802 then
                    (if h : i < 26761 then (if h : i < 26743 then checkRangeFast_sound m5i_br_chk_1392 (by omega) (by omega) else (if h : i < 26753 then checkRangeFast_sound m5i_br_chk_1393 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1394 (by omega) (by omega))) else (if h : i < 26778 then checkRangeFast_sound m5i_br_chk_1395 (by omega) (by omega) else (if h : i < 26786 then checkRangeFast_sound m5i_br_chk_1396 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1397 (by omega) (by omega))))
                  else
                    (if h : i < 26846 then (if h : i < 26810 then checkRangeFast_sound m5i_br_chk_1398 (by omega) (by omega) else (if h : i < 26828 then checkRangeFast_sound m5i_br_chk_1399 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1400 (by omega) (by omega))) else (if h : i < 26858 then checkRangeFast_sound m5i_br_chk_1401 (by omega) (by omega) else (if h : i < 26874 then checkRangeFast_sound m5i_br_chk_1402 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1403 (by omega) (by omega))))
              else
                if h : i < 27100 then
                  if h : i < 26979 then
                    (if h : i < 26937 then (if h : i < 26909 then checkRangeFast_sound m5i_br_chk_1404 (by omega) (by omega) else (if h : i < 26921 then checkRangeFast_sound m5i_br_chk_1405 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1406 (by omega) (by omega))) else (if h : i < 26948 then checkRangeFast_sound m5i_br_chk_1407 (by omega) (by omega) else (if h : i < 26959 then checkRangeFast_sound m5i_br_chk_1408 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1409 (by omega) (by omega))))
                  else
                    (if h : i < 27047 then (if h : i < 27002 then checkRangeFast_sound m5i_br_chk_1410 (by omega) (by omega) else (if h : i < 27025 then checkRangeFast_sound m5i_br_chk_1411 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1412 (by omega) (by omega))) else (if h : i < 27067 then checkRangeFast_sound m5i_br_chk_1413 (by omega) (by omega) else (if h : i < 27080 then checkRangeFast_sound m5i_br_chk_1414 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1415 (by omega) (by omega))))
                else
                  if h : i < 27230 then
                    (if h : i < 27165 then (if h : i < 27123 then checkRangeFast_sound m5i_br_chk_1416 (by omega) (by omega) else (if h : i < 27145 then checkRangeFast_sound m5i_br_chk_1417 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1418 (by omega) (by omega))) else (if h : i < 27185 then checkRangeFast_sound m5i_br_chk_1419 (by omega) (by omega) else (if h : i < 27208 then checkRangeFast_sound m5i_br_chk_1420 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1421 (by omega) (by omega))))
                  else
                    (if h : i < 27295 then (if h : i < 27248 then checkRangeFast_sound m5i_br_chk_1422 (by omega) (by omega) else (if h : i < 27272 then checkRangeFast_sound m5i_br_chk_1423 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1424 (by omega) (by omega))) else (if h : i < 27317 then checkRangeFast_sound m5i_br_chk_1425 (by omega) (by omega) else (if h : i < 27340 then checkRangeFast_sound m5i_br_chk_1426 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1427 (by omega) (by omega))))
          else
            if h : i < 28251 then
              if h : i < 27780 then
                if h : i < 27595 then
                  if h : i < 27475 then
                    (if h : i < 27410 then (if h : i < 27361 then checkRangeFast_sound m5i_br_chk_1428 (by omega) (by omega) else (if h : i < 27386 then checkRangeFast_sound m5i_br_chk_1429 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1430 (by omega) (by omega))) else (if h : i < 27430 then checkRangeFast_sound m5i_br_chk_1431 (by omega) (by omega) else (if h : i < 27451 then checkRangeFast_sound m5i_br_chk_1432 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1433 (by omega) (by omega))))
                  else
                    (if h : i < 27533 then (if h : i < 27498 then checkRangeFast_sound m5i_br_chk_1434 (by omega) (by omega) else (if h : i < 27517 then checkRangeFast_sound m5i_br_chk_1435 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1436 (by omega) (by omega))) else (if h : i < 27552 then checkRangeFast_sound m5i_br_chk_1437 (by omega) (by omega) else (if h : i < 27573 then checkRangeFast_sound m5i_br_chk_1438 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1439 (by omega) (by omega))))
                else
                  if h : i < 27691 then
                    (if h : i < 27649 then (if h : i < 27617 then checkRangeFast_sound m5i_br_chk_1440 (by omega) (by omega) else (if h : i < 27637 then checkRangeFast_sound m5i_br_chk_1441 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1442 (by omega) (by omega))) else (if h : i < 27668 then checkRangeFast_sound m5i_br_chk_1443 (by omega) (by omega) else (if h : i < 27678 then checkRangeFast_sound m5i_br_chk_1444 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1445 (by omega) (by omega))))
                  else
                    (if h : i < 27741 then (if h : i < 27704 then checkRangeFast_sound m5i_br_chk_1446 (by omega) (by omega) else (if h : i < 27723 then checkRangeFast_sound m5i_br_chk_1447 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1448 (by omega) (by omega))) else (if h : i < 27757 then checkRangeFast_sound m5i_br_chk_1449 (by omega) (by omega) else (if h : i < 27769 then checkRangeFast_sound m5i_br_chk_1450 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1451 (by omega) (by omega))))
              else
                if h : i < 28030 then
                  if h : i < 27909 then
                    (if h : i < 27847 then (if h : i < 27801 then checkRangeFast_sound m5i_br_chk_1452 (by omega) (by omega) else (if h : i < 27824 then checkRangeFast_sound m5i_br_chk_1453 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1454 (by omega) (by omega))) else (if h : i < 27867 then checkRangeFast_sound m5i_br_chk_1455 (by omega) (by omega) else (if h : i < 27890 then checkRangeFast_sound m5i_br_chk_1456 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1457 (by omega) (by omega))))
                  else
                    (if h : i < 27977 then (if h : i < 27933 then checkRangeFast_sound m5i_br_chk_1458 (by omega) (by omega) else (if h : i < 27954 then checkRangeFast_sound m5i_br_chk_1459 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1460 (by omega) (by omega))) else (if h : i < 27981 then checkRangeFast_sound m5i_br_chk_1461 (by omega) (by omega) else (if h : i < 28009 then checkRangeFast_sound m5i_br_chk_1462 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1463 (by omega) (by omega))))
                else
                  if h : i < 28131 then
                    (if h : i < 28078 then (if h : i < 28039 then checkRangeFast_sound m5i_br_chk_1464 (by omega) (by omega) else (if h : i < 28062 then checkRangeFast_sound m5i_br_chk_1465 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1466 (by omega) (by omega))) else (if h : i < 28098 then checkRangeFast_sound m5i_br_chk_1467 (by omega) (by omega) else (if h : i < 28118 then checkRangeFast_sound m5i_br_chk_1468 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1469 (by omega) (by omega))))
                  else
                    (if h : i < 28190 then (if h : i < 28154 then checkRangeFast_sound m5i_br_chk_1470 (by omega) (by omega) else (if h : i < 28178 then checkRangeFast_sound m5i_br_chk_1471 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1472 (by omega) (by omega))) else (if h : i < 28213 then checkRangeFast_sound m5i_br_chk_1473 (by omega) (by omega) else (if h : i < 28236 then checkRangeFast_sound m5i_br_chk_1474 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1475 (by omega) (by omega))))
            else
              if h : i < 28637 then
                if h : i < 28481 then
                  if h : i < 28356 then
                    (if h : i < 28305 then (if h : i < 28270 then checkRangeFast_sound m5i_br_chk_1476 (by omega) (by omega) else (if h : i < 28281 then checkRangeFast_sound m5i_br_chk_1477 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1478 (by omega) (by omega))) else (if h : i < 28315 then checkRangeFast_sound m5i_br_chk_1479 (by omega) (by omega) else (if h : i < 28336 then checkRangeFast_sound m5i_br_chk_1480 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1481 (by omega) (by omega))))
                  else
                    (if h : i < 28425 then (if h : i < 28379 then checkRangeFast_sound m5i_br_chk_1482 (by omega) (by omega) else (if h : i < 28403 then checkRangeFast_sound m5i_br_chk_1483 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1484 (by omega) (by omega))) else (if h : i < 28439 then checkRangeFast_sound m5i_br_chk_1485 (by omega) (by omega) else (if h : i < 28462 then checkRangeFast_sound m5i_br_chk_1486 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1487 (by omega) (by omega))))
                else
                  if h : i < 28560 then
                    (if h : i < 28512 then (if h : i < 28489 then checkRangeFast_sound m5i_br_chk_1488 (by omega) (by omega) else (if h : i < 28504 then checkRangeFast_sound m5i_br_chk_1489 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1490 (by omega) (by omega))) else (if h : i < 28533 then checkRangeFast_sound m5i_br_chk_1491 (by omega) (by omega) else (if h : i < 28552 then checkRangeFast_sound m5i_br_chk_1492 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1493 (by omega) (by omega))))
                  else
                    (if h : i < 28593 then (if h : i < 28568 then checkRangeFast_sound m5i_br_chk_1494 (by omega) (by omega) else (if h : i < 28585 then checkRangeFast_sound m5i_br_chk_1495 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1496 (by omega) (by omega))) else (if h : i < 28609 then checkRangeFast_sound m5i_br_chk_1497 (by omega) (by omega) else (if h : i < 28617 then checkRangeFast_sound m5i_br_chk_1498 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1499 (by omega) (by omega))))
              else
                if h : i < 28830 then
                  if h : i < 28727 then
                    (if h : i < 28687 then (if h : i < 28656 then checkRangeFast_sound m5i_br_chk_1500 (by omega) (by omega) else (if h : i < 28665 then checkRangeFast_sound m5i_br_chk_1501 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1502 (by omega) (by omega))) else (if h : i < 28699 then checkRangeFast_sound m5i_br_chk_1503 (by omega) (by omega) else (if h : i < 28716 then checkRangeFast_sound m5i_br_chk_1504 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1505 (by omega) (by omega))))
                  else
                    (if h : i < 28765 then (if h : i < 28743 then checkRangeFast_sound m5i_br_chk_1506 (by omega) (by omega) else (if h : i < 28756 then checkRangeFast_sound m5i_br_chk_1507 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1508 (by omega) (by omega))) else (if h : i < 28788 then checkRangeFast_sound m5i_br_chk_1509 (by omega) (by omega) else (if h : i < 28809 then checkRangeFast_sound m5i_br_chk_1510 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1511 (by omega) (by omega))))
                else
                  if h : i < 28950 then
                    (if h : i < 28885 then (if h : i < 28852 then checkRangeFast_sound m5i_br_chk_1512 (by omega) (by omega) else (if h : i < 28872 then checkRangeFast_sound m5i_br_chk_1513 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1514 (by omega) (by omega))) else (if h : i < 28904 then checkRangeFast_sound m5i_br_chk_1515 (by omega) (by omega) else (if h : i < 28928 then checkRangeFast_sound m5i_br_chk_1516 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1517 (by omega) (by omega))))
                  else
                    (if h : i < 29013 then (if h : i < 28970 then checkRangeFast_sound m5i_br_chk_1518 (by omega) (by omega) else (if h : i < 28990 then checkRangeFast_sound m5i_br_chk_1519 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1520 (by omega) (by omega))) else (if h : i < 29034 then checkRangeFast_sound m5i_br_chk_1521 (by omega) (by omega) else (if h : i < 29053 then checkRangeFast_sound m5i_br_chk_1522 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1523 (by omega) (by omega))))
private theorem m5i_br_all_2 : ∀ i, 29077 ≤ i → i < 42302 → (m5i_checkBrAt) i = true := fun i hlo hi =>
      if h : i < 35938 then
        if h : i < 32572 then
          if h : i < 30812 then
            if h : i < 29972 then
              if h : i < 29508 then
                if h : i < 29300 then
                  if h : i < 29166 then
                    (if h : i < 29122 then (if h : i < 29100 then checkRangeFast_sound m5i_br_chk_1524 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1525 (by omega) (by omega)) else (if h : i < 29145 then checkRangeFast_sound m5i_br_chk_1526 (by omega) (by omega) else (if h : i < 29163 then checkRangeFast_sound m5i_br_chk_1527 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1528 (by omega) (by omega))))
                  else
                    (if h : i < 29234 then (if h : i < 29191 then checkRangeFast_sound m5i_br_chk_1529 (by omega) (by omega) else (if h : i < 29215 then checkRangeFast_sound m5i_br_chk_1530 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1531 (by omega) (by omega))) else (if h : i < 29255 then checkRangeFast_sound m5i_br_chk_1532 (by omega) (by omega) else (if h : i < 29276 then checkRangeFast_sound m5i_br_chk_1533 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1534 (by omega) (by omega))))
                else
                  if h : i < 29426 then
                    (if h : i < 29356 then (if h : i < 29320 then checkRangeFast_sound m5i_br_chk_1535 (by omega) (by omega) else (if h : i < 29337 then checkRangeFast_sound m5i_br_chk_1536 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1537 (by omega) (by omega))) else (if h : i < 29379 then checkRangeFast_sound m5i_br_chk_1538 (by omega) (by omega) else (if h : i < 29403 then checkRangeFast_sound m5i_br_chk_1539 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1540 (by omega) (by omega))))
                  else
                    (if h : i < 29475 then (if h : i < 29443 then checkRangeFast_sound m5i_br_chk_1541 (by omega) (by omega) else (if h : i < 29455 then checkRangeFast_sound m5i_br_chk_1542 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1543 (by omega) (by omega))) else (if h : i < 29484 then checkRangeFast_sound m5i_br_chk_1544 (by omega) (by omega) else (if h : i < 29496 then checkRangeFast_sound m5i_br_chk_1545 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1546 (by omega) (by omega))))
              else
                if h : i < 29743 then
                  if h : i < 29606 then
                    (if h : i < 29560 then (if h : i < 29523 then checkRangeFast_sound m5i_br_chk_1547 (by omega) (by omega) else (if h : i < 29543 then checkRangeFast_sound m5i_br_chk_1548 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1549 (by omega) (by omega))) else (if h : i < 29573 then checkRangeFast_sound m5i_br_chk_1550 (by omega) (by omega) else (if h : i < 29584 then checkRangeFast_sound m5i_br_chk_1551 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1552 (by omega) (by omega))))
                  else
                    (if h : i < 29672 then (if h : i < 29629 then checkRangeFast_sound m5i_br_chk_1553 (by omega) (by omega) else (if h : i < 29652 then checkRangeFast_sound m5i_br_chk_1554 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1555 (by omega) (by omega))) else (if h : i < 29695 then checkRangeFast_sound m5i_br_chk_1556 (by omega) (by omega) else (if h : i < 29719 then checkRangeFast_sound m5i_br_chk_1557 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1558 (by omega) (by omega))))
                else
                  if h : i < 29866 then
                    (if h : i < 29815 then (if h : i < 29766 then checkRangeFast_sound m5i_br_chk_1559 (by omega) (by omega) else (if h : i < 29786 then checkRangeFast_sound m5i_br_chk_1560 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1561 (by omega) (by omega))) else (if h : i < 29835 then checkRangeFast_sound m5i_br_chk_1562 (by omega) (by omega) else (if h : i < 29844 then checkRangeFast_sound m5i_br_chk_1563 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1564 (by omega) (by omega))))
                  else
                    (if h : i < 29917 then (if h : i < 29882 then checkRangeFast_sound m5i_br_chk_1565 (by omega) (by omega) else (if h : i < 29893 then checkRangeFast_sound m5i_br_chk_1566 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1567 (by omega) (by omega))) else (if h : i < 29933 then checkRangeFast_sound m5i_br_chk_1568 (by omega) (by omega) else (if h : i < 29952 then checkRangeFast_sound m5i_br_chk_1569 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1570 (by omega) (by omega))))
            else
              if h : i < 30394 then
                if h : i < 30212 then
                  if h : i < 30090 then
                    (if h : i < 30041 then (if h : i < 29994 then checkRangeFast_sound m5i_br_chk_1571 (by omega) (by omega) else (if h : i < 30017 then checkRangeFast_sound m5i_br_chk_1572 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1573 (by omega) (by omega))) else (if h : i < 30058 then checkRangeFast_sound m5i_br_chk_1574 (by omega) (by omega) else (if h : i < 30077 then checkRangeFast_sound m5i_br_chk_1575 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1576 (by omega) (by omega))))
                  else
                    (if h : i < 30149 then (if h : i < 30114 then checkRangeFast_sound m5i_br_chk_1577 (by omega) (by omega) else (if h : i < 30125 then checkRangeFast_sound m5i_br_chk_1578 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1579 (by omega) (by omega))) else (if h : i < 30167 then checkRangeFast_sound m5i_br_chk_1580 (by omega) (by omega) else (if h : i < 30190 then checkRangeFast_sound m5i_br_chk_1581 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1582 (by omega) (by omega))))
                else
                  if h : i < 30315 then
                    (if h : i < 30282 then (if h : i < 30234 then checkRangeFast_sound m5i_br_chk_1583 (by omega) (by omega) else (if h : i < 30258 then checkRangeFast_sound m5i_br_chk_1584 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1585 (by omega) (by omega))) else (if h : i < 30292 then checkRangeFast_sound m5i_br_chk_1586 (by omega) (by omega) else (if h : i < 30306 then checkRangeFast_sound m5i_br_chk_1587 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1588 (by omega) (by omega))))
                  else
                    (if h : i < 30361 then (if h : i < 30331 then checkRangeFast_sound m5i_br_chk_1589 (by omega) (by omega) else (if h : i < 30351 then checkRangeFast_sound m5i_br_chk_1590 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1591 (by omega) (by omega))) else (if h : i < 30369 then checkRangeFast_sound m5i_br_chk_1592 (by omega) (by omega) else (if h : i < 30386 then checkRangeFast_sound m5i_br_chk_1593 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1594 (by omega) (by omega))))
              else
                if h : i < 30562 then
                  if h : i < 30472 then
                    (if h : i < 30433 then (if h : i < 30409 then checkRangeFast_sound m5i_br_chk_1595 (by omega) (by omega) else (if h : i < 30417 then checkRangeFast_sound m5i_br_chk_1596 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1597 (by omega) (by omega))) else (if h : i < 30446 then checkRangeFast_sound m5i_br_chk_1598 (by omega) (by omega) else (if h : i < 30464 then checkRangeFast_sound m5i_br_chk_1599 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1600 (by omega) (by omega))))
                  else
                    (if h : i < 30525 then (if h : i < 30496 then checkRangeFast_sound m5i_br_chk_1601 (by omega) (by omega) else (if h : i < 30505 then checkRangeFast_sound m5i_br_chk_1602 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1603 (by omega) (by omega))) else (if h : i < 30540 then checkRangeFast_sound m5i_br_chk_1604 (by omega) (by omega) else (if h : i < 30549 then checkRangeFast_sound m5i_br_chk_1605 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1606 (by omega) (by omega))))
                else
                  if h : i < 30680 then
                    (if h : i < 30613 then (if h : i < 30570 then checkRangeFast_sound m5i_br_chk_1607 (by omega) (by omega) else (if h : i < 30590 then checkRangeFast_sound m5i_br_chk_1608 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1609 (by omega) (by omega))) else (if h : i < 30637 then checkRangeFast_sound m5i_br_chk_1610 (by omega) (by omega) else (if h : i < 30657 then checkRangeFast_sound m5i_br_chk_1611 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1612 (by omega) (by omega))))
                  else
                    (if h : i < 30742 then (if h : i < 30700 then checkRangeFast_sound m5i_br_chk_1613 (by omega) (by omega) else (if h : i < 30719 then checkRangeFast_sound m5i_br_chk_1614 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1615 (by omega) (by omega))) else (if h : i < 30765 then checkRangeFast_sound m5i_br_chk_1616 (by omega) (by omega) else (if h : i < 30788 then checkRangeFast_sound m5i_br_chk_1617 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1618 (by omega) (by omega))))
          else
            if h : i < 31660 then
              if h : i < 31271 then
                if h : i < 31045 then
                  if h : i < 30917 then
                    (if h : i < 30856 then (if h : i < 30834 then checkRangeFast_sound m5i_br_chk_1619 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1620 (by omega) (by omega)) else (if h : i < 30875 then checkRangeFast_sound m5i_br_chk_1621 (by omega) (by omega) else (if h : i < 30896 then checkRangeFast_sound m5i_br_chk_1622 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1623 (by omega) (by omega))))
                  else
                    (if h : i < 30982 then (if h : i < 30940 then checkRangeFast_sound m5i_br_chk_1624 (by omega) (by omega) else (if h : i < 30964 then checkRangeFast_sound m5i_br_chk_1625 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1626 (by omega) (by omega))) else (if h : i < 31006 then checkRangeFast_sound m5i_br_chk_1627 (by omega) (by omega) else (if h : i < 31014 then checkRangeFast_sound m5i_br_chk_1628 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1629 (by omega) (by omega))))
                else
                  if h : i < 31146 then
                    (if h : i < 31097 then (if h : i < 31066 then checkRangeFast_sound m5i_br_chk_1630 (by omega) (by omega) else (if h : i < 31075 then checkRangeFast_sound m5i_br_chk_1631 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1632 (by omega) (by omega))) else (if h : i < 31112 then checkRangeFast_sound m5i_br_chk_1633 (by omega) (by omega) else (if h : i < 31123 then checkRangeFast_sound m5i_br_chk_1634 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1635 (by omega) (by omega))))
                  else
                    (if h : i < 31203 then (if h : i < 31161 then checkRangeFast_sound m5i_br_chk_1636 (by omega) (by omega) else (if h : i < 31183 then checkRangeFast_sound m5i_br_chk_1637 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1638 (by omega) (by omega))) else (if h : i < 31225 then checkRangeFast_sound m5i_br_chk_1639 (by omega) (by omega) else (if h : i < 31247 then checkRangeFast_sound m5i_br_chk_1640 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1641 (by omega) (by omega))))
              else
                if h : i < 31513 then
                  if h : i < 31379 then
                    (if h : i < 31320 then (if h : i < 31289 then checkRangeFast_sound m5i_br_chk_1642 (by omega) (by omega) else (if h : i < 31305 then checkRangeFast_sound m5i_br_chk_1643 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1644 (by omega) (by omega))) else (if h : i < 31343 then checkRangeFast_sound m5i_br_chk_1645 (by omega) (by omega) else (if h : i < 31355 then checkRangeFast_sound m5i_br_chk_1646 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1647 (by omega) (by omega))))
                  else
                    (if h : i < 31445 then (if h : i < 31397 then checkRangeFast_sound m5i_br_chk_1648 (by omega) (by omega) else (if h : i < 31421 then checkRangeFast_sound m5i_br_chk_1649 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1650 (by omega) (by omega))) else (if h : i < 31467 then checkRangeFast_sound m5i_br_chk_1651 (by omega) (by omega) else (if h : i < 31489 then checkRangeFast_sound m5i_br_chk_1652 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1653 (by omega) (by omega))))
                else
                  if h : i < 31590 then
                    (if h : i < 31545 then (if h : i < 31522 then checkRangeFast_sound m5i_br_chk_1654 (by omega) (by omega) else (if h : i < 31535 then checkRangeFast_sound m5i_br_chk_1655 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1656 (by omega) (by omega))) else (if h : i < 31553 then checkRangeFast_sound m5i_br_chk_1657 (by omega) (by omega) else (if h : i < 31576 then checkRangeFast_sound m5i_br_chk_1658 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1659 (by omega) (by omega))))
                  else
                    (if h : i < 31623 then (if h : i < 31598 then checkRangeFast_sound m5i_br_chk_1660 (by omega) (by omega) else (if h : i < 31615 then checkRangeFast_sound m5i_br_chk_1661 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1662 (by omega) (by omega))) else (if h : i < 31638 then checkRangeFast_sound m5i_br_chk_1663 (by omega) (by omega) else (if h : i < 31646 then checkRangeFast_sound m5i_br_chk_1664 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1665 (by omega) (by omega))))
            else
              if h : i < 32106 then
                if h : i < 31844 then
                  if h : i < 31752 then
                    (if h : i < 31700 then (if h : i < 31675 then checkRangeFast_sound m5i_br_chk_1666 (by omega) (by omega) else (if h : i < 31692 then checkRangeFast_sound m5i_br_chk_1667 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1668 (by omega) (by omega))) else (if h : i < 31723 then checkRangeFast_sound m5i_br_chk_1669 (by omega) (by omega) else (if h : i < 31733 then checkRangeFast_sound m5i_br_chk_1670 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1671 (by omega) (by omega))))
                  else
                    (if h : i < 31790 then (if h : i < 31765 then checkRangeFast_sound m5i_br_chk_1672 (by omega) (by omega) else (if h : i < 31777 then checkRangeFast_sound m5i_br_chk_1673 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1674 (by omega) (by omega))) else (if h : i < 31798 then checkRangeFast_sound m5i_br_chk_1675 (by omega) (by omega) else (if h : i < 31821 then checkRangeFast_sound m5i_br_chk_1676 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1677 (by omega) (by omega))))
                else
                  if h : i < 31973 then
                    (if h : i < 31911 then (if h : i < 31868 then checkRangeFast_sound m5i_br_chk_1678 (by omega) (by omega) else (if h : i < 31888 then checkRangeFast_sound m5i_br_chk_1679 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1680 (by omega) (by omega))) else (if h : i < 31931 then checkRangeFast_sound m5i_br_chk_1681 (by omega) (by omega) else (if h : i < 31950 then checkRangeFast_sound m5i_br_chk_1682 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1683 (by omega) (by omega))))
                  else
                    (if h : i < 32043 then (if h : i < 31996 then checkRangeFast_sound m5i_br_chk_1684 (by omega) (by omega) else (if h : i < 32019 then checkRangeFast_sound m5i_br_chk_1685 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1686 (by omega) (by omega))) else (if h : i < 32065 then checkRangeFast_sound m5i_br_chk_1687 (by omega) (by omega) else (if h : i < 32087 then checkRangeFast_sound m5i_br_chk_1688 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1689 (by omega) (by omega))))
              else
                if h : i < 32343 then
                  if h : i < 32237 then
                    (if h : i < 32171 then (if h : i < 32127 then checkRangeFast_sound m5i_br_chk_1690 (by omega) (by omega) else (if h : i < 32148 then checkRangeFast_sound m5i_br_chk_1691 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1692 (by omega) (by omega))) else (if h : i < 32195 then checkRangeFast_sound m5i_br_chk_1693 (by omega) (by omega) else (if h : i < 32213 then checkRangeFast_sound m5i_br_chk_1694 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1695 (by omega) (by omega))))
                  else
                    (if h : i < 32297 then (if h : i < 32245 then checkRangeFast_sound m5i_br_chk_1696 (by omega) (by omega) else (if h : i < 32276 then checkRangeFast_sound m5i_br_chk_1697 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1698 (by omega) (by omega))) else (if h : i < 32306 then checkRangeFast_sound m5i_br_chk_1699 (by omega) (by omega) else (if h : i < 32328 then checkRangeFast_sound m5i_br_chk_1700 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1701 (by omega) (by omega))))
                else
                  if h : i < 32455 then
                    (if h : i < 32392 then (if h : i < 32353 then checkRangeFast_sound m5i_br_chk_1702 (by omega) (by omega) else (if h : i < 32377 then checkRangeFast_sound m5i_br_chk_1703 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1704 (by omega) (by omega))) else (if h : i < 32414 then checkRangeFast_sound m5i_br_chk_1705 (by omega) (by omega) else (if h : i < 32434 then checkRangeFast_sound m5i_br_chk_1706 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1707 (by omega) (by omega))))
                  else
                    (if h : i < 32518 then (if h : i < 32475 then checkRangeFast_sound m5i_br_chk_1708 (by omega) (by omega) else (if h : i < 32499 then checkRangeFast_sound m5i_br_chk_1709 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1710 (by omega) (by omega))) else (if h : i < 32529 then checkRangeFast_sound m5i_br_chk_1711 (by omega) (by omega) else (if h : i < 32550 then checkRangeFast_sound m5i_br_chk_1712 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1713 (by omega) (by omega))))
        else
          if h : i < 34188 then
            if h : i < 33382 then
              if h : i < 32928 then
                if h : i < 32774 then
                  if h : i < 32673 then
                    (if h : i < 32607 then (if h : i < 32585 then checkRangeFast_sound m5i_br_chk_1714 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1715 (by omega) (by omega)) else (if h : i < 32626 then checkRangeFast_sound m5i_br_chk_1716 (by omega) (by omega) else (if h : i < 32650 then checkRangeFast_sound m5i_br_chk_1717 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1718 (by omega) (by omega))))
                  else
                    (if h : i < 32734 then (if h : i < 32696 then checkRangeFast_sound m5i_br_chk_1719 (by omega) (by omega) else (if h : i < 32710 then checkRangeFast_sound m5i_br_chk_1720 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1721 (by omega) (by omega))) else (if h : i < 32751 then checkRangeFast_sound m5i_br_chk_1722 (by omega) (by omega) else (if h : i < 32759 then checkRangeFast_sound m5i_br_chk_1723 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1724 (by omega) (by omega))))
                else
                  if h : i < 32853 then
                    (if h : i < 32820 then (if h : i < 32782 then checkRangeFast_sound m5i_br_chk_1725 (by omega) (by omega) else (if h : i < 32805 then checkRangeFast_sound m5i_br_chk_1726 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1727 (by omega) (by omega))) else (if h : i < 32828 then checkRangeFast_sound m5i_br_chk_1728 (by omega) (by omega) else (if h : i < 32844 then checkRangeFast_sound m5i_br_chk_1729 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1730 (by omega) (by omega))))
                  else
                    (if h : i < 32884 then (if h : i < 32868 then checkRangeFast_sound m5i_br_chk_1731 (by omega) (by omega) else (if h : i < 32876 then checkRangeFast_sound m5i_br_chk_1732 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1733 (by omega) (by omega))) else (if h : i < 32903 then checkRangeFast_sound m5i_br_chk_1734 (by omega) (by omega) else (if h : i < 32920 then checkRangeFast_sound m5i_br_chk_1735 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1736 (by omega) (by omega))))
              else
                if h : i < 33129 then
                  if h : i < 33015 then
                    (if h : i < 32977 then (if h : i < 32947 then checkRangeFast_sound m5i_br_chk_1737 (by omega) (by omega) else (if h : i < 32961 then checkRangeFast_sound m5i_br_chk_1738 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1739 (by omega) (by omega))) else (if h : i < 32989 then checkRangeFast_sound m5i_br_chk_1740 (by omega) (by omega) else (if h : i < 33004 then checkRangeFast_sound m5i_br_chk_1741 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1742 (by omega) (by omega))))
                  else
                    (if h : i < 33067 then (if h : i < 33025 then checkRangeFast_sound m5i_br_chk_1743 (by omega) (by omega) else (if h : i < 33044 then checkRangeFast_sound m5i_br_chk_1744 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1745 (by omega) (by omega))) else (if h : i < 33088 then checkRangeFast_sound m5i_br_chk_1746 (by omega) (by omega) else (if h : i < 33110 then checkRangeFast_sound m5i_br_chk_1747 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1748 (by omega) (by omega))))
                else
                  if h : i < 33250 then
                    (if h : i < 33181 then (if h : i < 33143 then checkRangeFast_sound m5i_br_chk_1749 (by omega) (by omega) else (if h : i < 33162 then checkRangeFast_sound m5i_br_chk_1750 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1751 (by omega) (by omega))) else (if h : i < 33204 then checkRangeFast_sound m5i_br_chk_1752 (by omega) (by omega) else (if h : i < 33227 then checkRangeFast_sound m5i_br_chk_1753 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1754 (by omega) (by omega))))
                  else
                    (if h : i < 33322 then (if h : i < 33274 then checkRangeFast_sound m5i_br_chk_1755 (by omega) (by omega) else (if h : i < 33298 then checkRangeFast_sound m5i_br_chk_1756 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1757 (by omega) (by omega))) else (if h : i < 33344 then checkRangeFast_sound m5i_br_chk_1758 (by omega) (by omega) else (if h : i < 33368 then checkRangeFast_sound m5i_br_chk_1759 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1760 (by omega) (by omega))))
            else
              if h : i < 33816 then
                if h : i < 33606 then
                  if h : i < 33507 then
                    (if h : i < 33444 then (if h : i < 33402 then checkRangeFast_sound m5i_br_chk_1761 (by omega) (by omega) else (if h : i < 33426 then checkRangeFast_sound m5i_br_chk_1762 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1763 (by omega) (by omega))) else (if h : i < 33468 then checkRangeFast_sound m5i_br_chk_1764 (by omega) (by omega) else (if h : i < 33476 then checkRangeFast_sound m5i_br_chk_1765 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1766 (by omega) (by omega))))
                  else
                    (if h : i < 33559 then (if h : i < 33528 then checkRangeFast_sound m5i_br_chk_1767 (by omega) (by omega) else (if h : i < 33537 then checkRangeFast_sound m5i_br_chk_1768 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1769 (by omega) (by omega))) else (if h : i < 33572 then checkRangeFast_sound m5i_br_chk_1770 (by omega) (by omega) else (if h : i < 33583 then checkRangeFast_sound m5i_br_chk_1771 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1772 (by omega) (by omega))))
                else
                  if h : i < 33714 then
                    (if h : i < 33655 then (if h : i < 33621 then checkRangeFast_sound m5i_br_chk_1773 (by omega) (by omega) else (if h : i < 33631 then checkRangeFast_sound m5i_br_chk_1774 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1775 (by omega) (by omega))) else (if h : i < 33679 then checkRangeFast_sound m5i_br_chk_1776 (by omega) (by omega) else (if h : i < 33690 then checkRangeFast_sound m5i_br_chk_1777 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1778 (by omega) (by omega))))
                  else
                    (if h : i < 33767 then (if h : i < 33736 then checkRangeFast_sound m5i_br_chk_1779 (by omega) (by omega) else (if h : i < 33753 then checkRangeFast_sound m5i_br_chk_1780 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1781 (by omega) (by omega))) else (if h : i < 33781 then checkRangeFast_sound m5i_br_chk_1782 (by omega) (by omega) else (if h : i < 33803 then checkRangeFast_sound m5i_br_chk_1783 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1784 (by omega) (by omega))))
              else
                if h : i < 34031 then
                  if h : i < 33940 then
                    (if h : i < 33881 then (if h : i < 33838 then checkRangeFast_sound m5i_br_chk_1785 (by omega) (by omega) else (if h : i < 33857 then checkRangeFast_sound m5i_br_chk_1786 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1787 (by omega) (by omega))) else (if h : i < 33904 then checkRangeFast_sound m5i_br_chk_1788 (by omega) (by omega) else (if h : i < 33927 then checkRangeFast_sound m5i_br_chk_1789 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1790 (by omega) (by omega))))
                  else
                    (if h : i < 33988 then (if h : i < 33964 then checkRangeFast_sound m5i_br_chk_1791 (by omega) (by omega) else (if h : i < 33980 then checkRangeFast_sound m5i_br_chk_1792 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1793 (by omega) (by omega))) else (if h : i < 34003 then checkRangeFast_sound m5i_br_chk_1794 (by omega) (by omega) else (if h : i < 34011 then checkRangeFast_sound m5i_br_chk_1795 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1796 (by omega) (by omega))))
                else
                  if h : i < 34105 then
                    (if h : i < 34070 then (if h : i < 34049 then checkRangeFast_sound m5i_br_chk_1797 (by omega) (by omega) else (if h : i < 34057 then checkRangeFast_sound m5i_br_chk_1798 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1799 (by omega) (by omega))) else (if h : i < 34082 then checkRangeFast_sound m5i_br_chk_1800 (by omega) (by omega) else (if h : i < 34090 then checkRangeFast_sound m5i_br_chk_1801 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1802 (by omega) (by omega))))
                  else
                    (if h : i < 34140 then (if h : i < 34113 then checkRangeFast_sound m5i_br_chk_1803 (by omega) (by omega) else (if h : i < 34131 then checkRangeFast_sound m5i_br_chk_1804 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1805 (by omega) (by omega))) else (if h : i < 34156 then checkRangeFast_sound m5i_br_chk_1806 (by omega) (by omega) else (if h : i < 34164 then checkRangeFast_sound m5i_br_chk_1807 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1808 (by omega) (by omega))))
          else
            if h : i < 35109 then
              if h : i < 34663 then
                if h : i < 34393 then
                  if h : i < 34261 then
                    (if h : i < 34231 then (if h : i < 34197 then checkRangeFast_sound m5i_br_chk_1809 (by omega) (by omega) else (if h : i < 34217 then checkRangeFast_sound m5i_br_chk_1810 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1811 (by omega) (by omega))) else (if h : i < 34240 then checkRangeFast_sound m5i_br_chk_1812 (by omega) (by omega) else (if h : i < 34253 then checkRangeFast_sound m5i_br_chk_1813 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1814 (by omega) (by omega))))
                  else
                    (if h : i < 34330 then (if h : i < 34283 then checkRangeFast_sound m5i_br_chk_1815 (by omega) (by omega) else (if h : i < 34306 then checkRangeFast_sound m5i_br_chk_1816 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1817 (by omega) (by omega))) else (if h : i < 34350 then checkRangeFast_sound m5i_br_chk_1818 (by omega) (by omega) else (if h : i < 34370 then checkRangeFast_sound m5i_br_chk_1819 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1820 (by omega) (by omega))))
                else
                  if h : i < 34529 then
                    (if h : i < 34458 then (if h : i < 34412 then checkRangeFast_sound m5i_br_chk_1821 (by omega) (by omega) else (if h : i < 34435 then checkRangeFast_sound m5i_br_chk_1822 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1823 (by omega) (by omega))) else (if h : i < 34481 then checkRangeFast_sound m5i_br_chk_1824 (by omega) (by omega) else (if h : i < 34505 then checkRangeFast_sound m5i_br_chk_1825 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1826 (by omega) (by omega))))
                  else
                    (if h : i < 34600 then (if h : i < 34553 then checkRangeFast_sound m5i_br_chk_1827 (by omega) (by omega) else (if h : i < 34577 then checkRangeFast_sound m5i_br_chk_1828 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1829 (by omega) (by omega))) else (if h : i < 34620 then checkRangeFast_sound m5i_br_chk_1830 (by omega) (by omega) else (if h : i < 34641 then checkRangeFast_sound m5i_br_chk_1831 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1832 (by omega) (by omega))))
              else
                if h : i < 34882 then
                  if h : i < 34788 then
                    (if h : i < 34737 then (if h : i < 34687 then checkRangeFast_sound m5i_br_chk_1833 (by omega) (by omega) else (if h : i < 34707 then checkRangeFast_sound m5i_br_chk_1834 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1835 (by omega) (by omega))) else (if h : i < 34759 then checkRangeFast_sound m5i_br_chk_1836 (by omega) (by omega) else (if h : i < 34767 then checkRangeFast_sound m5i_br_chk_1837 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1838 (by omega) (by omega))))
                  else
                    (if h : i < 34834 then (if h : i < 34802 then checkRangeFast_sound m5i_br_chk_1839 (by omega) (by omega) else (if h : i < 34812 then checkRangeFast_sound m5i_br_chk_1840 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1841 (by omega) (by omega))) else (if h : i < 34850 then checkRangeFast_sound m5i_br_chk_1842 (by omega) (by omega) else (if h : i < 34860 then checkRangeFast_sound m5i_br_chk_1843 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1844 (by omega) (by omega))))
                else
                  if h : i < 34991 then
                    (if h : i < 34943 then (if h : i < 34905 then checkRangeFast_sound m5i_br_chk_1845 (by omega) (by omega) else (if h : i < 34919 then checkRangeFast_sound m5i_br_chk_1846 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1847 (by omega) (by omega))) else (if h : i < 34967 then checkRangeFast_sound m5i_br_chk_1848 (by omega) (by omega) else (if h : i < 34983 then checkRangeFast_sound m5i_br_chk_1849 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1850 (by omega) (by omega))))
                  else
                    (if h : i < 35044 then (if h : i < 35010 then checkRangeFast_sound m5i_br_chk_1851 (by omega) (by omega) else (if h : i < 35029 then checkRangeFast_sound m5i_br_chk_1852 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1853 (by omega) (by omega))) else (if h : i < 35065 then checkRangeFast_sound m5i_br_chk_1854 (by omega) (by omega) else (if h : i < 35086 then checkRangeFast_sound m5i_br_chk_1855 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1856 (by omega) (by omega))))
            else
              if h : i < 35455 then
                if h : i < 35295 then
                  if h : i < 35218 then
                    (if h : i < 35170 then (if h : i < 35132 then checkRangeFast_sound m5i_br_chk_1857 (by omega) (by omega) else (if h : i < 35154 then checkRangeFast_sound m5i_br_chk_1858 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1859 (by omega) (by omega))) else (if h : i < 35193 then checkRangeFast_sound m5i_br_chk_1860 (by omega) (by omega) else (if h : i < 35210 then checkRangeFast_sound m5i_br_chk_1861 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1862 (by omega) (by omega))))
                  else
                    (if h : i < 35260 then (if h : i < 35233 then checkRangeFast_sound m5i_br_chk_1863 (by omega) (by omega) else (if h : i < 35241 then checkRangeFast_sound m5i_br_chk_1864 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1865 (by omega) (by omega))) else (if h : i < 35278 then checkRangeFast_sound m5i_br_chk_1866 (by omega) (by omega) else (if h : i < 35287 then checkRangeFast_sound m5i_br_chk_1867 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1868 (by omega) (by omega))))
                else
                  if h : i < 35368 then
                    (if h : i < 35335 then (if h : i < 35312 then checkRangeFast_sound m5i_br_chk_1869 (by omega) (by omega) else (if h : i < 35320 then checkRangeFast_sound m5i_br_chk_1870 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1871 (by omega) (by omega))) else (if h : i < 35343 then checkRangeFast_sound m5i_br_chk_1872 (by omega) (by omega) else (if h : i < 35359 then checkRangeFast_sound m5i_br_chk_1873 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1874 (by omega) (by omega))))
                  else
                    (if h : i < 35414 then (if h : i < 35384 then checkRangeFast_sound m5i_br_chk_1875 (by omega) (by omega) else (if h : i < 35392 then checkRangeFast_sound m5i_br_chk_1876 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1877 (by omega) (by omega))) else (if h : i < 35425 then checkRangeFast_sound m5i_br_chk_1878 (by omega) (by omega) else (if h : i < 35443 then checkRangeFast_sound m5i_br_chk_1879 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1880 (by omega) (by omega))))
              else
                if h : i < 35673 then
                  if h : i < 35550 then
                    (if h : i < 35489 then (if h : i < 35468 then checkRangeFast_sound m5i_br_chk_1881 (by omega) (by omega) else (if h : i < 35481 then checkRangeFast_sound m5i_br_chk_1882 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1883 (by omega) (by omega))) else (if h : i < 35512 then checkRangeFast_sound m5i_br_chk_1884 (by omega) (by omega) else (if h : i < 35529 then checkRangeFast_sound m5i_br_chk_1885 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1886 (by omega) (by omega))))
                  else
                    (if h : i < 35605 then (if h : i < 35572 then checkRangeFast_sound m5i_br_chk_1887 (by omega) (by omega) else (if h : i < 35590 then checkRangeFast_sound m5i_br_chk_1888 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1889 (by omega) (by omega))) else (if h : i < 35629 then checkRangeFast_sound m5i_br_chk_1890 (by omega) (by omega) else (if h : i < 35650 then checkRangeFast_sound m5i_br_chk_1891 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1892 (by omega) (by omega))))
                else
                  if h : i < 35810 then
                    (if h : i < 35738 then (if h : i < 35697 then checkRangeFast_sound m5i_br_chk_1893 (by omega) (by omega) else (if h : i < 35714 then checkRangeFast_sound m5i_br_chk_1894 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1895 (by omega) (by omega))) else (if h : i < 35762 then checkRangeFast_sound m5i_br_chk_1896 (by omega) (by omega) else (if h : i < 35786 then checkRangeFast_sound m5i_br_chk_1897 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1898 (by omega) (by omega))))
                  else
                    (if h : i < 35876 then (if h : i < 35832 then checkRangeFast_sound m5i_br_chk_1899 (by omega) (by omega) else (if h : i < 35853 then checkRangeFast_sound m5i_br_chk_1900 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1901 (by omega) (by omega))) else (if h : i < 35898 then checkRangeFast_sound m5i_br_chk_1902 (by omega) (by omega) else (if h : i < 35921 then checkRangeFast_sound m5i_br_chk_1903 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1904 (by omega) (by omega))))
      else
        if h : i < 39110 then
          if h : i < 37575 then
            if h : i < 36681 then
              if h : i < 36344 then
                if h : i < 36135 then
                  if h : i < 36033 then
                    (if h : i < 35990 then (if h : i < 35967 then checkRangeFast_sound m5i_br_chk_1905 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1906 (by omega) (by omega)) else (if h : i < 35998 then checkRangeFast_sound m5i_br_chk_1907 (by omega) (by omega) else (if h : i < 36019 then checkRangeFast_sound m5i_br_chk_1908 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1909 (by omega) (by omega))))
                  else
                    (if h : i < 36080 then (if h : i < 36042 then checkRangeFast_sound m5i_br_chk_1910 (by omega) (by omega) else (if h : i < 36062 then checkRangeFast_sound m5i_br_chk_1911 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1912 (by omega) (by omega))) else (if h : i < 36090 then checkRangeFast_sound m5i_br_chk_1913 (by omega) (by omega) else (if h : i < 36112 then checkRangeFast_sound m5i_br_chk_1914 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1915 (by omega) (by omega))))
                else
                  if h : i < 36239 then
                    (if h : i < 36192 then (if h : i < 36148 then checkRangeFast_sound m5i_br_chk_1916 (by omega) (by omega) else (if h : i < 36168 then checkRangeFast_sound m5i_br_chk_1917 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1918 (by omega) (by omega))) else (if h : i < 36210 then checkRangeFast_sound m5i_br_chk_1919 (by omega) (by omega) else (if h : i < 36220 then checkRangeFast_sound m5i_br_chk_1920 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1921 (by omega) (by omega))))
                  else
                    (if h : i < 36281 then (if h : i < 36247 then checkRangeFast_sound m5i_br_chk_1922 (by omega) (by omega) else (if h : i < 36271 then checkRangeFast_sound m5i_br_chk_1923 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1924 (by omega) (by omega))) else (if h : i < 36303 then checkRangeFast_sound m5i_br_chk_1925 (by omega) (by omega) else (if h : i < 36321 then checkRangeFast_sound m5i_br_chk_1926 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1927 (by omega) (by omega))))
              else
                if h : i < 36525 then
                  if h : i < 36448 then
                    (if h : i < 36401 then (if h : i < 36366 then checkRangeFast_sound m5i_br_chk_1928 (by omega) (by omega) else (if h : i < 36389 then checkRangeFast_sound m5i_br_chk_1929 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1930 (by omega) (by omega))) else (if h : i < 36424 then checkRangeFast_sound m5i_br_chk_1931 (by omega) (by omega) else (if h : i < 36440 then checkRangeFast_sound m5i_br_chk_1932 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1933 (by omega) (by omega))))
                  else
                    (if h : i < 36488 then (if h : i < 36463 then checkRangeFast_sound m5i_br_chk_1934 (by omega) (by omega) else (if h : i < 36471 then checkRangeFast_sound m5i_br_chk_1935 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1936 (by omega) (by omega))) else (if h : i < 36507 then checkRangeFast_sound m5i_br_chk_1937 (by omega) (by omega) else (if h : i < 36517 then checkRangeFast_sound m5i_br_chk_1938 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1939 (by omega) (by omega))))
                else
                  if h : i < 36597 then
                    (if h : i < 36564 then (if h : i < 36541 then checkRangeFast_sound m5i_br_chk_1940 (by omega) (by omega) else (if h : i < 36549 then checkRangeFast_sound m5i_br_chk_1941 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1942 (by omega) (by omega))) else (if h : i < 36572 then checkRangeFast_sound m5i_br_chk_1943 (by omega) (by omega) else (if h : i < 36588 then checkRangeFast_sound m5i_br_chk_1944 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1945 (by omega) (by omega))))
                  else
                    (if h : i < 36640 then (if h : i < 36613 then checkRangeFast_sound m5i_br_chk_1946 (by omega) (by omega) else (if h : i < 36621 then checkRangeFast_sound m5i_br_chk_1947 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1948 (by omega) (by omega))) else (if h : i < 36653 then checkRangeFast_sound m5i_br_chk_1949 (by omega) (by omega) else (if h : i < 36667 then checkRangeFast_sound m5i_br_chk_1950 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1951 (by omega) (by omega))))
            else
              if h : i < 37161 then
                if h : i < 36896 then
                  if h : i < 36769 then
                    (if h : i < 36716 then (if h : i < 36695 then checkRangeFast_sound m5i_br_chk_1952 (by omega) (by omega) else (if h : i < 36703 then checkRangeFast_sound m5i_br_chk_1953 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1954 (by omega) (by omega))) else (if h : i < 36724 then checkRangeFast_sound m5i_br_chk_1955 (by omega) (by omega) else (if h : i < 36746 then checkRangeFast_sound m5i_br_chk_1956 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1957 (by omega) (by omega))))
                  else
                    (if h : i < 36832 then (if h : i < 36792 then checkRangeFast_sound m5i_br_chk_1958 (by omega) (by omega) else (if h : i < 36812 then checkRangeFast_sound m5i_br_chk_1959 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1960 (by omega) (by omega))) else (if h : i < 36852 then checkRangeFast_sound m5i_br_chk_1961 (by omega) (by omega) else (if h : i < 36873 then checkRangeFast_sound m5i_br_chk_1962 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1963 (by omega) (by omega))))
                else
                  if h : i < 37030 then
                    (if h : i < 36967 then (if h : i < 36920 then checkRangeFast_sound m5i_br_chk_1964 (by omega) (by omega) else (if h : i < 36943 then checkRangeFast_sound m5i_br_chk_1965 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1966 (by omega) (by omega))) else (if h : i < 36988 then checkRangeFast_sound m5i_br_chk_1967 (by omega) (by omega) else (if h : i < 37011 then checkRangeFast_sound m5i_br_chk_1968 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1969 (by omega) (by omega))))
                  else
                    (if h : i < 37095 then (if h : i < 37052 then checkRangeFast_sound m5i_br_chk_1970 (by omega) (by omega) else (if h : i < 37072 then checkRangeFast_sound m5i_br_chk_1971 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1972 (by omega) (by omega))) else (if h : i < 37119 then checkRangeFast_sound m5i_br_chk_1973 (by omega) (by omega) else (if h : i < 37137 then checkRangeFast_sound m5i_br_chk_1974 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1975 (by omega) (by omega))))
              else
                if h : i < 37365 then
                  if h : i < 37263 then
                    (if h : i < 37221 then (if h : i < 37169 then checkRangeFast_sound m5i_br_chk_1976 (by omega) (by omega) else (if h : i < 37198 then checkRangeFast_sound m5i_br_chk_1977 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1978 (by omega) (by omega))) else (if h : i < 37229 then checkRangeFast_sound m5i_br_chk_1979 (by omega) (by omega) else (if h : i < 37249 then checkRangeFast_sound m5i_br_chk_1980 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1981 (by omega) (by omega))))
                  else
                    (if h : i < 37308 then (if h : i < 37272 then checkRangeFast_sound m5i_br_chk_1982 (by omega) (by omega) else (if h : i < 37290 then checkRangeFast_sound m5i_br_chk_1983 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1984 (by omega) (by omega))) else (if h : i < 37319 then checkRangeFast_sound m5i_br_chk_1985 (by omega) (by omega) else (if h : i < 37343 then checkRangeFast_sound m5i_br_chk_1986 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1987 (by omega) (by omega))))
                else
                  if h : i < 37470 then
                    (if h : i < 37423 then (if h : i < 37379 then checkRangeFast_sound m5i_br_chk_1988 (by omega) (by omega) else (if h : i < 37399 then checkRangeFast_sound m5i_br_chk_1989 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1990 (by omega) (by omega))) else (if h : i < 37441 then checkRangeFast_sound m5i_br_chk_1991 (by omega) (by omega) else (if h : i < 37451 then checkRangeFast_sound m5i_br_chk_1992 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1993 (by omega) (by omega))))
                  else
                    (if h : i < 37512 then (if h : i < 37478 then checkRangeFast_sound m5i_br_chk_1994 (by omega) (by omega) else (if h : i < 37502 then checkRangeFast_sound m5i_br_chk_1995 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1996 (by omega) (by omega))) else (if h : i < 37534 then checkRangeFast_sound m5i_br_chk_1997 (by omega) (by omega) else (if h : i < 37552 then checkRangeFast_sound m5i_br_chk_1998 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_1999 (by omega) (by omega))))
          else
            if h : i < 38368 then
              if h : i < 37890 then
                if h : i < 37748 then
                  if h : i < 37671 then
                    (if h : i < 37620 then (if h : i < 37597 then checkRangeFast_sound m5i_br_chk_2000 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2001 (by omega) (by omega)) else (if h : i < 37632 then checkRangeFast_sound m5i_br_chk_2002 (by omega) (by omega) else (if h : i < 37655 then checkRangeFast_sound m5i_br_chk_2003 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2004 (by omega) (by omega))))
                  else
                    (if h : i < 37702 then (if h : i < 37679 then checkRangeFast_sound m5i_br_chk_2005 (by omega) (by omega) else (if h : i < 37694 then checkRangeFast_sound m5i_br_chk_2006 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2007 (by omega) (by omega))) else (if h : i < 37719 then checkRangeFast_sound m5i_br_chk_2008 (by omega) (by omega) else (if h : i < 37738 then checkRangeFast_sound m5i_br_chk_2009 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2010 (by omega) (by omega))))
                else
                  if h : i < 37817 then
                    (if h : i < 37779 then (if h : i < 37756 then checkRangeFast_sound m5i_br_chk_2011 (by omega) (by omega) else (if h : i < 37771 then checkRangeFast_sound m5i_br_chk_2012 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2013 (by omega) (by omega))) else (if h : i < 37794 then checkRangeFast_sound m5i_br_chk_2014 (by omega) (by omega) else (if h : i < 37802 then checkRangeFast_sound m5i_br_chk_2015 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2016 (by omega) (by omega))))
                  else
                    (if h : i < 37850 then (if h : i < 37826 then checkRangeFast_sound m5i_br_chk_2017 (by omega) (by omega) else (if h : i < 37839 then checkRangeFast_sound m5i_br_chk_2018 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2019 (by omega) (by omega))) else (if h : i < 37858 then checkRangeFast_sound m5i_br_chk_2020 (by omega) (by omega) else (if h : i < 37882 then checkRangeFast_sound m5i_br_chk_2021 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2022 (by omega) (by omega))))
              else
                if h : i < 38103 then
                  if h : i < 37975 then
                    (if h : i < 37932 then (if h : i < 37910 then checkRangeFast_sound m5i_br_chk_2023 (by omega) (by omega) else (if h : i < 37924 then checkRangeFast_sound m5i_br_chk_2024 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2025 (by omega) (by omega))) else (if h : i < 37944 then checkRangeFast_sound m5i_br_chk_2026 (by omega) (by omega) else (if h : i < 37952 then checkRangeFast_sound m5i_br_chk_2027 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2028 (by omega) (by omega))))
                  else
                    (if h : i < 38042 then (if h : i < 37999 then checkRangeFast_sound m5i_br_chk_2029 (by omega) (by omega) else (if h : i < 38023 then checkRangeFast_sound m5i_br_chk_2030 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2031 (by omega) (by omega))) else (if h : i < 38063 then checkRangeFast_sound m5i_br_chk_2032 (by omega) (by omega) else (if h : i < 38083 then checkRangeFast_sound m5i_br_chk_2033 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2034 (by omega) (by omega))))
                else
                  if h : i < 38238 then
                    (if h : i < 38174 then (if h : i < 38127 then checkRangeFast_sound m5i_br_chk_2035 (by omega) (by omega) else (if h : i < 38151 then checkRangeFast_sound m5i_br_chk_2036 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2037 (by omega) (by omega))) else (if h : i < 38198 then checkRangeFast_sound m5i_br_chk_2038 (by omega) (by omega) else (if h : i < 38219 then checkRangeFast_sound m5i_br_chk_2039 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2040 (by omega) (by omega))))
                  else
                    (if h : i < 38303 then (if h : i < 38261 then checkRangeFast_sound m5i_br_chk_2041 (by omega) (by omega) else (if h : i < 38283 then checkRangeFast_sound m5i_br_chk_2042 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2043 (by omega) (by omega))) else (if h : i < 38326 then checkRangeFast_sound m5i_br_chk_2044 (by omega) (by omega) else (if h : i < 38350 then checkRangeFast_sound m5i_br_chk_2045 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2046 (by omega) (by omega))))
            else
              if h : i < 38765 then
                if h : i < 38555 then
                  if h : i < 38477 then
                    (if h : i < 38428 then (if h : i < 38392 then checkRangeFast_sound m5i_br_chk_2047 (by omega) (by omega) else (if h : i < 38400 then checkRangeFast_sound m5i_br_chk_2048 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2049 (by omega) (by omega))) else (if h : i < 38451 then checkRangeFast_sound m5i_br_chk_2050 (by omega) (by omega) else (if h : i < 38459 then checkRangeFast_sound m5i_br_chk_2051 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2052 (by omega) (by omega))))
                  else
                    (if h : i < 38510 then (if h : i < 38493 then checkRangeFast_sound m5i_br_chk_2053 (by omega) (by omega) else (if h : i < 38502 then checkRangeFast_sound m5i_br_chk_2054 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2055 (by omega) (by omega))) else (if h : i < 38533 then checkRangeFast_sound m5i_br_chk_2056 (by omega) (by omega) else (if h : i < 38547 then checkRangeFast_sound m5i_br_chk_2057 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2058 (by omega) (by omega))))
                else
                  if h : i < 38674 then
                    (if h : i < 38612 then (if h : i < 38577 then checkRangeFast_sound m5i_br_chk_2059 (by omega) (by omega) else (if h : i < 38601 then checkRangeFast_sound m5i_br_chk_2060 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2061 (by omega) (by omega))) else (if h : i < 38635 then checkRangeFast_sound m5i_br_chk_2062 (by omega) (by omega) else (if h : i < 38658 then checkRangeFast_sound m5i_br_chk_2063 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2064 (by omega) (by omega))))
                  else
                    (if h : i < 38710 then (if h : i < 38683 then checkRangeFast_sound m5i_br_chk_2065 (by omega) (by omega) else (if h : i < 38702 then checkRangeFast_sound m5i_br_chk_2066 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2067 (by omega) (by omega))) else (if h : i < 38733 then checkRangeFast_sound m5i_br_chk_2068 (by omega) (by omega) else (if h : i < 38743 then checkRangeFast_sound m5i_br_chk_2069 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2070 (by omega) (by omega))))
              else
                if h : i < 38963 then
                  if h : i < 38882 then
                    (if h : i < 38825 then (if h : i < 38782 then checkRangeFast_sound m5i_br_chk_2071 (by omega) (by omega) else (if h : i < 38805 then checkRangeFast_sound m5i_br_chk_2072 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2073 (by omega) (by omega))) else (if h : i < 38847 then checkRangeFast_sound m5i_br_chk_2074 (by omega) (by omega) else (if h : i < 38861 then checkRangeFast_sound m5i_br_chk_2075 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2076 (by omega) (by omega))))
                  else
                    (if h : i < 38921 then (if h : i < 38900 then checkRangeFast_sound m5i_br_chk_2077 (by omega) (by omega) else (if h : i < 38908 then checkRangeFast_sound m5i_br_chk_2078 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2079 (by omega) (by omega))) else (if h : i < 38931 then checkRangeFast_sound m5i_br_chk_2080 (by omega) (by omega) else (if h : i < 38939 then checkRangeFast_sound m5i_br_chk_2081 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2082 (by omega) (by omega))))
                else
                  if h : i < 39031 then
                    (if h : i < 39000 then (if h : i < 38977 then checkRangeFast_sound m5i_br_chk_2083 (by omega) (by omega) else (if h : i < 38985 then checkRangeFast_sound m5i_br_chk_2084 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2085 (by omega) (by omega))) else (if h : i < 39008 then checkRangeFast_sound m5i_br_chk_2086 (by omega) (by omega) else (if h : i < 39022 then checkRangeFast_sound m5i_br_chk_2087 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2088 (by omega) (by omega))))
                  else
                    (if h : i < 39063 then (if h : i < 39039 then checkRangeFast_sound m5i_br_chk_2089 (by omega) (by omega) else (if h : i < 39055 then checkRangeFast_sound m5i_br_chk_2090 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2091 (by omega) (by omega))) else (if h : i < 39079 then checkRangeFast_sound m5i_br_chk_2092 (by omega) (by omega) else (if h : i < 39087 then checkRangeFast_sound m5i_br_chk_2093 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2094 (by omega) (by omega))))
        else
          if h : i < 40712 then
            if h : i < 39940 then
              if h : i < 39526 then
                if h : i < 39273 then
                  if h : i < 39169 then
                    (if h : i < 39135 then (if h : i < 39118 then checkRangeFast_sound m5i_br_chk_2095 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2096 (by omega) (by omega)) else (if h : i < 39145 then checkRangeFast_sound m5i_br_chk_2097 (by omega) (by omega) else (if h : i < 39159 then checkRangeFast_sound m5i_br_chk_2098 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2099 (by omega) (by omega))))
                  else
                    (if h : i < 39208 then (if h : i < 39178 then checkRangeFast_sound m5i_br_chk_2100 (by omega) (by omega) else (if h : i < 39186 then checkRangeFast_sound m5i_br_chk_2101 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2102 (by omega) (by omega))) else (if h : i < 39230 then checkRangeFast_sound m5i_br_chk_2103 (by omega) (by omega) else (if h : i < 39254 then checkRangeFast_sound m5i_br_chk_2104 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2105 (by omega) (by omega))))
                else
                  if h : i < 39403 then
                    (if h : i < 39334 then (if h : i < 39294 then checkRangeFast_sound m5i_br_chk_2106 (by omega) (by omega) else (if h : i < 39314 then checkRangeFast_sound m5i_br_chk_2107 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2108 (by omega) (by omega))) else (if h : i < 39358 then checkRangeFast_sound m5i_br_chk_2109 (by omega) (by omega) else (if h : i < 39381 then checkRangeFast_sound m5i_br_chk_2110 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2111 (by omega) (by omega))))
                  else
                    (if h : i < 39464 then (if h : i < 39419 then checkRangeFast_sound m5i_br_chk_2112 (by omega) (by omega) else (if h : i < 39443 then checkRangeFast_sound m5i_br_chk_2113 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2114 (by omega) (by omega))) else (if h : i < 39487 then checkRangeFast_sound m5i_br_chk_2115 (by omega) (by omega) else (if h : i < 39509 then checkRangeFast_sound m5i_br_chk_2116 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2117 (by omega) (by omega))))
              else
                if h : i < 39741 then
                  if h : i < 39658 then
                    (if h : i < 39590 then (if h : i < 39547 then checkRangeFast_sound m5i_br_chk_2118 (by omega) (by omega) else (if h : i < 39569 then checkRangeFast_sound m5i_br_chk_2119 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2120 (by omega) (by omega))) else (if h : i < 39614 then checkRangeFast_sound m5i_br_chk_2121 (by omega) (by omega) else (if h : i < 39631 then checkRangeFast_sound m5i_br_chk_2122 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2123 (by omega) (by omega))))
                  else
                    (if h : i < 39708 then (if h : i < 39682 then checkRangeFast_sound m5i_br_chk_2124 (by omega) (by omega) else (if h : i < 39690 then checkRangeFast_sound m5i_br_chk_2125 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2126 (by omega) (by omega))) else (if h : i < 39724 then checkRangeFast_sound m5i_br_chk_2127 (by omega) (by omega) else (if h : i < 39733 then checkRangeFast_sound m5i_br_chk_2128 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2129 (by omega) (by omega))))
                else
                  if h : i < 39843 then
                    (if h : i < 39786 then (if h : i < 39764 then checkRangeFast_sound m5i_br_chk_2130 (by omega) (by omega) else (if h : i < 39778 then checkRangeFast_sound m5i_br_chk_2131 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2132 (by omega) (by omega))) else (if h : i < 39808 then checkRangeFast_sound m5i_br_chk_2133 (by omega) (by omega) else (if h : i < 39832 then checkRangeFast_sound m5i_br_chk_2134 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2135 (by omega) (by omega))))
                  else
                    (if h : i < 39905 then (if h : i < 39866 then checkRangeFast_sound m5i_br_chk_2136 (by omega) (by omega) else (if h : i < 39889 then checkRangeFast_sound m5i_br_chk_2137 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2138 (by omega) (by omega))) else (if h : i < 39913 then checkRangeFast_sound m5i_br_chk_2139 (by omega) (by omega) else (if h : i < 39932 then checkRangeFast_sound m5i_br_chk_2140 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2141 (by omega) (by omega))))
            else
              if h : i < 40292 then
                if h : i < 40149 then
                  if h : i < 40056 then
                    (if h : i < 39996 then (if h : i < 39964 then checkRangeFast_sound m5i_br_chk_2142 (by omega) (by omega) else (if h : i < 39974 then checkRangeFast_sound m5i_br_chk_2143 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2144 (by omega) (by omega))) else (if h : i < 40013 then checkRangeFast_sound m5i_br_chk_2145 (by omega) (by omega) else (if h : i < 40036 then checkRangeFast_sound m5i_br_chk_2146 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2147 (by omega) (by omega))))
                  else
                    (if h : i < 40111 then (if h : i < 40071 then checkRangeFast_sound m5i_br_chk_2148 (by omega) (by omega) else (if h : i < 40091 then checkRangeFast_sound m5i_br_chk_2149 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2150 (by omega) (by omega))) else (if h : i < 40129 then checkRangeFast_sound m5i_br_chk_2151 (by omega) (by omega) else (if h : i < 40138 then checkRangeFast_sound m5i_br_chk_2152 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2153 (by omega) (by omega))))
                else
                  if h : i < 40229 then
                    (if h : i < 40190 then (if h : i < 40160 then checkRangeFast_sound m5i_br_chk_2154 (by omega) (by omega) else (if h : i < 40168 then checkRangeFast_sound m5i_br_chk_2155 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2156 (by omega) (by omega))) else (if h : i < 40206 then checkRangeFast_sound m5i_br_chk_2157 (by omega) (by omega) else (if h : i < 40214 then checkRangeFast_sound m5i_br_chk_2158 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2159 (by omega) (by omega))))
                  else
                    (if h : i < 40260 then (if h : i < 40237 then checkRangeFast_sound m5i_br_chk_2160 (by omega) (by omega) else (if h : i < 40245 then checkRangeFast_sound m5i_br_chk_2161 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2162 (by omega) (by omega))) else (if h : i < 40268 then checkRangeFast_sound m5i_br_chk_2163 (by omega) (by omega) else (if h : i < 40284 then checkRangeFast_sound m5i_br_chk_2164 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2165 (by omega) (by omega))))
              else
                if h : i < 40460 then
                  if h : i < 40374 then
                    (if h : i < 40338 then (if h : i < 40308 then checkRangeFast_sound m5i_br_chk_2166 (by omega) (by omega) else (if h : i < 40316 then checkRangeFast_sound m5i_br_chk_2167 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2168 (by omega) (by omega))) else (if h : i < 40347 then checkRangeFast_sound m5i_br_chk_2169 (by omega) (by omega) else (if h : i < 40362 then checkRangeFast_sound m5i_br_chk_2170 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2171 (by omega) (by omega))))
                  else
                    (if h : i < 40407 then (if h : i < 40388 then checkRangeFast_sound m5i_br_chk_2172 (by omega) (by omega) else (if h : i < 40396 then checkRangeFast_sound m5i_br_chk_2173 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2174 (by omega) (by omega))) else (if h : i < 40415 then checkRangeFast_sound m5i_br_chk_2175 (by omega) (by omega) else (if h : i < 40439 then checkRangeFast_sound m5i_br_chk_2176 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2177 (by omega) (by omega))))
                else
                  if h : i < 40587 then
                    (if h : i < 40520 then (if h : i < 40483 then checkRangeFast_sound m5i_br_chk_2178 (by omega) (by omega) else (if h : i < 40498 then checkRangeFast_sound m5i_br_chk_2179 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2180 (by omega) (by omega))) else (if h : i < 40542 then checkRangeFast_sound m5i_br_chk_2181 (by omega) (by omega) else (if h : i < 40564 then checkRangeFast_sound m5i_br_chk_2182 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2183 (by omega) (by omega))))
                  else
                    (if h : i < 40648 then (if h : i < 40609 then checkRangeFast_sound m5i_br_chk_2184 (by omega) (by omega) else (if h : i < 40626 then checkRangeFast_sound m5i_br_chk_2185 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2186 (by omega) (by omega))) else (if h : i < 40672 then checkRangeFast_sound m5i_br_chk_2187 (by omega) (by omega) else (if h : i < 40688 then checkRangeFast_sound m5i_br_chk_2188 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2189 (by omega) (by omega))))
          else
            if h : i < 41497 then
              if h : i < 41144 then
                if h : i < 40955 then
                  if h : i < 40845 then
                    (if h : i < 40776 then (if h : i < 40735 then checkRangeFast_sound m5i_br_chk_2190 (by omega) (by omega) else (if h : i < 40756 then checkRangeFast_sound m5i_br_chk_2191 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2192 (by omega) (by omega))) else (if h : i < 40800 then checkRangeFast_sound m5i_br_chk_2193 (by omega) (by omega) else (if h : i < 40821 then checkRangeFast_sound m5i_br_chk_2194 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2195 (by omega) (by omega))))
                  else
                    (if h : i < 40913 then (if h : i < 40862 then checkRangeFast_sound m5i_br_chk_2196 (by omega) (by omega) else (if h : i < 40889 then checkRangeFast_sound m5i_br_chk_2197 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2198 (by omega) (by omega))) else (if h : i < 40921 then checkRangeFast_sound m5i_br_chk_2199 (by omega) (by omega) else (if h : i < 40939 then checkRangeFast_sound m5i_br_chk_2200 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2201 (by omega) (by omega))))
                else
                  if h : i < 41039 then
                    (if h : i < 40996 then (if h : i < 40964 then checkRangeFast_sound m5i_br_chk_2202 (by omega) (by omega) else (if h : i < 40972 then checkRangeFast_sound m5i_br_chk_2203 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2204 (by omega) (by omega))) else (if h : i < 41009 then checkRangeFast_sound m5i_br_chk_2205 (by omega) (by omega) else (if h : i < 41017 then checkRangeFast_sound m5i_br_chk_2206 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2207 (by omega) (by omega))))
                  else
                    (if h : i < 41097 then (if h : i < 41063 then checkRangeFast_sound m5i_br_chk_2208 (by omega) (by omega) else (if h : i < 41074 then checkRangeFast_sound m5i_br_chk_2209 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2210 (by omega) (by omega))) else (if h : i < 41119 then checkRangeFast_sound m5i_br_chk_2211 (by omega) (by omega) else (if h : i < 41135 then checkRangeFast_sound m5i_br_chk_2212 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2213 (by omega) (by omega))))
              else
                if h : i < 41357 then
                  if h : i < 41244 then
                    (if h : i < 41194 then (if h : i < 41163 then checkRangeFast_sound m5i_br_chk_2214 (by omega) (by omega) else (if h : i < 41171 then checkRangeFast_sound m5i_br_chk_2215 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2216 (by omega) (by omega))) else (if h : i < 41203 then checkRangeFast_sound m5i_br_chk_2217 (by omega) (by omega) else (if h : i < 41226 then checkRangeFast_sound m5i_br_chk_2218 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2219 (by omega) (by omega))))
                  else
                    (if h : i < 41302 then (if h : i < 41267 then checkRangeFast_sound m5i_br_chk_2220 (by omega) (by omega) else (if h : i < 41287 then checkRangeFast_sound m5i_br_chk_2221 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2222 (by omega) (by omega))) else (if h : i < 41322 then checkRangeFast_sound m5i_br_chk_2223 (by omega) (by omega) else (if h : i < 41342 then checkRangeFast_sound m5i_br_chk_2224 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2225 (by omega) (by omega))))
                else
                  if h : i < 41435 then
                    (if h : i < 41389 then (if h : i < 41367 then checkRangeFast_sound m5i_br_chk_2226 (by omega) (by omega) else (if h : i < 41375 then checkRangeFast_sound m5i_br_chk_2227 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2228 (by omega) (by omega))) else (if h : i < 41397 then checkRangeFast_sound m5i_br_chk_2229 (by omega) (by omega) else (if h : i < 41417 then checkRangeFast_sound m5i_br_chk_2230 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2231 (by omega) (by omega))))
                  else
                    (if h : i < 41466 then (if h : i < 41443 then checkRangeFast_sound m5i_br_chk_2232 (by omega) (by omega) else (if h : i < 41455 then checkRangeFast_sound m5i_br_chk_2233 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2234 (by omega) (by omega))) else (if h : i < 41474 then checkRangeFast_sound m5i_br_chk_2235 (by omega) (by omega) else (if h : i < 41489 then checkRangeFast_sound m5i_br_chk_2236 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2237 (by omega) (by omega))))
            else
              if h : i < 41879 then
                if h : i < 41640 then
                  if h : i < 41573 then
                    (if h : i < 41536 then (if h : i < 41513 then checkRangeFast_sound m5i_br_chk_2238 (by omega) (by omega) else (if h : i < 41521 then checkRangeFast_sound m5i_br_chk_2239 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2240 (by omega) (by omega))) else (if h : i < 41544 then checkRangeFast_sound m5i_br_chk_2241 (by omega) (by omega) else (if h : i < 41560 then checkRangeFast_sound m5i_br_chk_2242 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2243 (by omega) (by omega))))
                  else
                    (if h : i < 41607 then (if h : i < 41581 then checkRangeFast_sound m5i_br_chk_2244 (by omega) (by omega) else (if h : i < 41599 then checkRangeFast_sound m5i_br_chk_2245 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2246 (by omega) (by omega))) else (if h : i < 41621 then checkRangeFast_sound m5i_br_chk_2247 (by omega) (by omega) else (if h : i < 41631 then checkRangeFast_sound m5i_br_chk_2248 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2249 (by omega) (by omega))))
                else
                  if h : i < 41751 then
                    (if h : i < 41691 then (if h : i < 41648 then checkRangeFast_sound m5i_br_chk_2250 (by omega) (by omega) else (if h : i < 41670 then checkRangeFast_sound m5i_br_chk_2251 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2252 (by omega) (by omega))) else (if h : i < 41715 then checkRangeFast_sound m5i_br_chk_2253 (by omega) (by omega) else (if h : i < 41729 then checkRangeFast_sound m5i_br_chk_2254 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2255 (by omega) (by omega))))
                  else
                    (if h : i < 41818 then (if h : i < 41773 then checkRangeFast_sound m5i_br_chk_2256 (by omega) (by omega) else (if h : i < 41795 then checkRangeFast_sound m5i_br_chk_2257 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2258 (by omega) (by omega))) else (if h : i < 41840 then checkRangeFast_sound m5i_br_chk_2259 (by omega) (by omega) else (if h : i < 41857 then checkRangeFast_sound m5i_br_chk_2260 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2261 (by omega) (by omega))))
              else
                if h : i < 42119 then
                  if h : i < 41999 then
                    (if h : i < 41943 then (if h : i < 41903 then checkRangeFast_sound m5i_br_chk_2262 (by omega) (by omega) else (if h : i < 41919 then checkRangeFast_sound m5i_br_chk_2263 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2264 (by omega) (by omega))) else (if h : i < 41965 then checkRangeFast_sound m5i_br_chk_2265 (by omega) (by omega) else (if h : i < 41986 then checkRangeFast_sound m5i_br_chk_2266 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2267 (by omega) (by omega))))
                  else
                    (if h : i < 42061 then (if h : i < 42019 then checkRangeFast_sound m5i_br_chk_2268 (by omega) (by omega) else (if h : i < 42043 then checkRangeFast_sound m5i_br_chk_2269 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2270 (by omega) (by omega))) else (if h : i < 42085 then checkRangeFast_sound m5i_br_chk_2271 (by omega) (by omega) else (if h : i < 42093 then checkRangeFast_sound m5i_br_chk_2272 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2273 (by omega) (by omega))))
                else
                  if h : i < 42200 then
                    (if h : i < 42167 then (if h : i < 42142 then checkRangeFast_sound m5i_br_chk_2274 (by omega) (by omega) else (if h : i < 42151 then checkRangeFast_sound m5i_br_chk_2275 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2276 (by omega) (by omega))) else (if h : i < 42184 then checkRangeFast_sound m5i_br_chk_2277 (by omega) (by omega) else (if h : i < 42192 then checkRangeFast_sound m5i_br_chk_2278 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2279 (by omega) (by omega))))
                  else
                    (if h : i < 42245 then (if h : i < 42223 then checkRangeFast_sound m5i_br_chk_2280 (by omega) (by omega) else (if h : i < 42236 then checkRangeFast_sound m5i_br_chk_2281 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2282 (by omega) (by omega))) else (if h : i < 42267 then checkRangeFast_sound m5i_br_chk_2283 (by omega) (by omega) else (if h : i < 42290 then checkRangeFast_sound m5i_br_chk_2284 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2285 (by omega) (by omega))))
private theorem m5i_br_all_3 : ∀ i, 42302 ≤ i → i < 50727 → (m5i_checkBrAt) i = true := fun i hlo hi =>
      if h : i < 47686 then
        if h : i < 45188 then
          if h : i < 43801 then
            if h : i < 42974 then
              if h : i < 42662 then
                if h : i < 42476 then
                  if h : i < 42386 then
                    (if h : i < 42338 then (if h : i < 42320 then checkRangeFast_sound m5i_br_chk_2286 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2287 (by omega) (by omega)) else (if h : i < 42360 then checkRangeFast_sound m5i_br_chk_2288 (by omega) (by omega) else (if h : i < 42371 then checkRangeFast_sound m5i_br_chk_2289 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2290 (by omega) (by omega))))
                  else
                    (if h : i < 42429 then (if h : i < 42397 then checkRangeFast_sound m5i_br_chk_2291 (by omega) (by omega) else (if h : i < 42417 then checkRangeFast_sound m5i_br_chk_2292 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2293 (by omega) (by omega))) else (if h : i < 42437 then checkRangeFast_sound m5i_br_chk_2294 (by omega) (by omega) else (if h : i < 42460 then checkRangeFast_sound m5i_br_chk_2295 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2296 (by omega) (by omega))))
                else
                  if h : i < 42582 then
                    (if h : i < 42532 then (if h : i < 42498 then checkRangeFast_sound m5i_br_chk_2297 (by omega) (by omega) else (if h : i < 42518 then checkRangeFast_sound m5i_br_chk_2298 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2299 (by omega) (by omega))) else (if h : i < 42552 then checkRangeFast_sound m5i_br_chk_2300 (by omega) (by omega) else (if h : i < 42571 then checkRangeFast_sound m5i_br_chk_2301 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2302 (by omega) (by omega))))
                  else
                    (if h : i < 42619 then (if h : i < 42597 then checkRangeFast_sound m5i_br_chk_2303 (by omega) (by omega) else (if h : i < 42605 then checkRangeFast_sound m5i_br_chk_2304 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2305 (by omega) (by omega))) else (if h : i < 42627 then checkRangeFast_sound m5i_br_chk_2306 (by omega) (by omega) else (if h : i < 42645 then checkRangeFast_sound m5i_br_chk_2307 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2308 (by omega) (by omega))))
              else
                if h : i < 42801 then
                  if h : i < 42726 then
                    (if h : i < 42695 then (if h : i < 42672 then checkRangeFast_sound m5i_br_chk_2309 (by omega) (by omega) else (if h : i < 42680 then checkRangeFast_sound m5i_br_chk_2310 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2311 (by omega) (by omega))) else (if h : i < 42703 then checkRangeFast_sound m5i_br_chk_2312 (by omega) (by omega) else (if h : i < 42718 then checkRangeFast_sound m5i_br_chk_2313 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2314 (by omega) (by omega))))
                  else
                    (if h : i < 42757 then (if h : i < 42741 then checkRangeFast_sound m5i_br_chk_2315 (by omega) (by omega) else (if h : i < 42749 then checkRangeFast_sound m5i_br_chk_2316 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2317 (by omega) (by omega))) else (if h : i < 42772 then checkRangeFast_sound m5i_br_chk_2318 (by omega) (by omega) else (if h : i < 42780 then checkRangeFast_sound m5i_br_chk_2319 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2320 (by omega) (by omega))))
                else
                  if h : i < 42866 then
                    (if h : i < 42835 then (if h : i < 42809 then checkRangeFast_sound m5i_br_chk_2321 (by omega) (by omega) else (if h : i < 42824 then checkRangeFast_sound m5i_br_chk_2322 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2323 (by omega) (by omega))) else (if h : i < 42847 then checkRangeFast_sound m5i_br_chk_2324 (by omega) (by omega) else (if h : i < 42855 then checkRangeFast_sound m5i_br_chk_2325 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2326 (by omega) (by omega))))
                  else
                    (if h : i < 42915 then (if h : i < 42874 then checkRangeFast_sound m5i_br_chk_2327 (by omega) (by omega) else (if h : i < 42894 then checkRangeFast_sound m5i_br_chk_2328 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2329 (by omega) (by omega))) else (if h : i < 42938 then checkRangeFast_sound m5i_br_chk_2330 (by omega) (by omega) else (if h : i < 42957 then checkRangeFast_sound m5i_br_chk_2331 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2332 (by omega) (by omega))))
            else
              if h : i < 43422 then
                if h : i < 43215 then
                  if h : i < 43093 then
                    (if h : i < 43028 then (if h : i < 42990 then checkRangeFast_sound m5i_br_chk_2333 (by omega) (by omega) else (if h : i < 43012 then checkRangeFast_sound m5i_br_chk_2334 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2335 (by omega) (by omega))) else (if h : i < 43051 then checkRangeFast_sound m5i_br_chk_2336 (by omega) (by omega) else (if h : i < 43073 then checkRangeFast_sound m5i_br_chk_2337 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2338 (by omega) (by omega))))
                  else
                    (if h : i < 43150 then (if h : i < 43111 then checkRangeFast_sound m5i_br_chk_2339 (by omega) (by omega) else (if h : i < 43135 then checkRangeFast_sound m5i_br_chk_2340 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2341 (by omega) (by omega))) else (if h : i < 43174 then checkRangeFast_sound m5i_br_chk_2342 (by omega) (by omega) else (if h : i < 43195 then checkRangeFast_sound m5i_br_chk_2343 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2344 (by omega) (by omega))))
                else
                  if h : i < 43324 then
                    (if h : i < 43274 then (if h : i < 43228 then checkRangeFast_sound m5i_br_chk_2345 (by omega) (by omega) else (if h : i < 43250 then checkRangeFast_sound m5i_br_chk_2346 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2347 (by omega) (by omega))) else (if h : i < 43290 then checkRangeFast_sound m5i_br_chk_2348 (by omega) (by omega) else (if h : i < 43313 then checkRangeFast_sound m5i_br_chk_2349 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2350 (by omega) (by omega))))
                  else
                    (if h : i < 43381 then (if h : i < 43348 then checkRangeFast_sound m5i_br_chk_2351 (by omega) (by omega) else (if h : i < 43372 then checkRangeFast_sound m5i_br_chk_2352 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2353 (by omega) (by omega))) else (if h : i < 43389 then checkRangeFast_sound m5i_br_chk_2354 (by omega) (by omega) else (if h : i < 43413 then checkRangeFast_sound m5i_br_chk_2355 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2356 (by omega) (by omega))))
              else
                if h : i < 43606 then
                  if h : i < 43519 then
                    (if h : i < 43465 then (if h : i < 43430 then checkRangeFast_sound m5i_br_chk_2357 (by omega) (by omega) else (if h : i < 43452 then checkRangeFast_sound m5i_br_chk_2358 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2359 (by omega) (by omega))) else (if h : i < 43474 then checkRangeFast_sound m5i_br_chk_2360 (by omega) (by omega) else (if h : i < 43497 then checkRangeFast_sound m5i_br_chk_2361 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2362 (by omega) (by omega))))
                  else
                    (if h : i < 43564 then (if h : i < 43532 then checkRangeFast_sound m5i_br_chk_2363 (by omega) (by omega) else (if h : i < 43540 then checkRangeFast_sound m5i_br_chk_2364 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2365 (by omega) (by omega))) else (if h : i < 43585 then checkRangeFast_sound m5i_br_chk_2366 (by omega) (by omega) else (if h : i < 43598 then checkRangeFast_sound m5i_br_chk_2367 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2368 (by omega) (by omega))))
                else
                  if h : i < 43693 then
                    (if h : i < 43654 then (if h : i < 43624 then checkRangeFast_sound m5i_br_chk_2369 (by omega) (by omega) else (if h : i < 43632 then checkRangeFast_sound m5i_br_chk_2370 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2371 (by omega) (by omega))) else (if h : i < 43662 then checkRangeFast_sound m5i_br_chk_2372 (by omega) (by omega) else (if h : i < 43670 then checkRangeFast_sound m5i_br_chk_2373 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2374 (by omega) (by omega))))
                  else
                    (if h : i < 43751 then (if h : i < 43709 then checkRangeFast_sound m5i_br_chk_2375 (by omega) (by omega) else (if h : i < 43731 then checkRangeFast_sound m5i_br_chk_2376 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2377 (by omega) (by omega))) else (if h : i < 43764 then checkRangeFast_sound m5i_br_chk_2378 (by omega) (by omega) else (if h : i < 43783 then checkRangeFast_sound m5i_br_chk_2379 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2380 (by omega) (by omega))))
          else
            if h : i < 44494 then
              if h : i < 44076 then
                if h : i < 43932 then
                  if h : i < 43858 then
                    (if h : i < 43828 then (if h : i < 43813 then checkRangeFast_sound m5i_br_chk_2381 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2382 (by omega) (by omega)) else (if h : i < 43836 then checkRangeFast_sound m5i_br_chk_2383 (by omega) (by omega) else (if h : i < 43850 then checkRangeFast_sound m5i_br_chk_2384 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2385 (by omega) (by omega))))
                  else
                    (if h : i < 43901 then (if h : i < 43875 then checkRangeFast_sound m5i_br_chk_2386 (by omega) (by omega) else (if h : i < 43891 then checkRangeFast_sound m5i_br_chk_2387 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2388 (by omega) (by omega))) else (if h : i < 43909 then checkRangeFast_sound m5i_br_chk_2389 (by omega) (by omega) else (if h : i < 43924 then checkRangeFast_sound m5i_br_chk_2390 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2391 (by omega) (by omega))))
                else
                  if h : i < 44001 then
                    (if h : i < 43963 then (if h : i < 43946 then checkRangeFast_sound m5i_br_chk_2392 (by omega) (by omega) else (if h : i < 43955 then checkRangeFast_sound m5i_br_chk_2393 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2394 (by omega) (by omega))) else (if h : i < 43978 then checkRangeFast_sound m5i_br_chk_2395 (by omega) (by omega) else (if h : i < 43986 then checkRangeFast_sound m5i_br_chk_2396 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2397 (by omega) (by omega))))
                  else
                    (if h : i < 44038 then (if h : i < 44009 then checkRangeFast_sound m5i_br_chk_2398 (by omega) (by omega) else (if h : i < 44030 then checkRangeFast_sound m5i_br_chk_2399 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2400 (by omega) (by omega))) else (if h : i < 44046 then checkRangeFast_sound m5i_br_chk_2401 (by omega) (by omega) else (if h : i < 44064 then checkRangeFast_sound m5i_br_chk_2402 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2403 (by omega) (by omega))))
              else
                if h : i < 44259 then
                  if h : i < 44152 then
                    (if h : i < 44103 then (if h : i < 44084 then checkRangeFast_sound m5i_br_chk_2404 (by omega) (by omega) else (if h : i < 44095 then checkRangeFast_sound m5i_br_chk_2405 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2406 (by omega) (by omega))) else (if h : i < 44111 then checkRangeFast_sound m5i_br_chk_2407 (by omega) (by omega) else (if h : i < 44131 then checkRangeFast_sound m5i_br_chk_2408 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2409 (by omega) (by omega))))
                  else
                    (if h : i < 44208 then (if h : i < 44176 then checkRangeFast_sound m5i_br_chk_2410 (by omega) (by omega) else (if h : i < 44190 then checkRangeFast_sound m5i_br_chk_2411 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2412 (by omega) (by omega))) else (if h : i < 44222 then checkRangeFast_sound m5i_br_chk_2413 (by omega) (by omega) else (if h : i < 44246 then checkRangeFast_sound m5i_br_chk_2414 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2415 (by omega) (by omega))))
                else
                  if h : i < 44379 then
                    (if h : i < 44319 then (if h : i < 44282 then checkRangeFast_sound m5i_br_chk_2416 (by omega) (by omega) else (if h : i < 44303 then checkRangeFast_sound m5i_br_chk_2417 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2418 (by omega) (by omega))) else (if h : i < 44339 then checkRangeFast_sound m5i_br_chk_2419 (by omega) (by omega) else (if h : i < 44362 then checkRangeFast_sound m5i_br_chk_2420 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2421 (by omega) (by omega))))
                  else
                    (if h : i < 44441 then (if h : i < 44403 then checkRangeFast_sound m5i_br_chk_2422 (by omega) (by omega) else (if h : i < 44422 then checkRangeFast_sound m5i_br_chk_2423 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2424 (by omega) (by omega))) else (if h : i < 44457 then checkRangeFast_sound m5i_br_chk_2425 (by omega) (by omega) else (if h : i < 44471 then checkRangeFast_sound m5i_br_chk_2426 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2427 (by omega) (by omega))))
            else
              if h : i < 44859 then
                if h : i < 44693 then
                  if h : i < 44609 then
                    (if h : i < 44553 then (if h : i < 44511 then checkRangeFast_sound m5i_br_chk_2428 (by omega) (by omega) else (if h : i < 44530 then checkRangeFast_sound m5i_br_chk_2429 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2430 (by omega) (by omega))) else (if h : i < 44577 then checkRangeFast_sound m5i_br_chk_2431 (by omega) (by omega) else (if h : i < 44601 then checkRangeFast_sound m5i_br_chk_2432 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2433 (by omega) (by omega))))
                  else
                    (if h : i < 44650 then (if h : i < 44617 then checkRangeFast_sound m5i_br_chk_2434 (by omega) (by omega) else (if h : i < 44638 then checkRangeFast_sound m5i_br_chk_2435 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2436 (by omega) (by omega))) else (if h : i < 44658 then checkRangeFast_sound m5i_br_chk_2437 (by omega) (by omega) else (if h : i < 44675 then checkRangeFast_sound m5i_br_chk_2438 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2439 (by omega) (by omega))))
                else
                  if h : i < 44787 then
                    (if h : i < 44733 then (if h : i < 44702 then checkRangeFast_sound m5i_br_chk_2440 (by omega) (by omega) else (if h : i < 44710 then checkRangeFast_sound m5i_br_chk_2441 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2442 (by omega) (by omega))) else (if h : i < 44756 then checkRangeFast_sound m5i_br_chk_2443 (by omega) (by omega) else (if h : i < 44766 then checkRangeFast_sound m5i_br_chk_2444 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2445 (by omega) (by omega))))
                  else
                    (if h : i < 44827 then (if h : i < 44799 then checkRangeFast_sound m5i_br_chk_2446 (by omega) (by omega) else (if h : i < 44819 then checkRangeFast_sound m5i_br_chk_2447 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2448 (by omega) (by omega))) else (if h : i < 44835 then checkRangeFast_sound m5i_br_chk_2449 (by omega) (by omega) else (if h : i < 44851 then checkRangeFast_sound m5i_br_chk_2450 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2451 (by omega) (by omega))))
              else
                if h : i < 45054 then
                  if h : i < 44959 then
                    (if h : i < 44897 then (if h : i < 44879 then checkRangeFast_sound m5i_br_chk_2452 (by omega) (by omega) else (if h : i < 44889 then checkRangeFast_sound m5i_br_chk_2453 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2454 (by omega) (by omega))) else (if h : i < 44921 then checkRangeFast_sound m5i_br_chk_2455 (by omega) (by omega) else (if h : i < 44937 then checkRangeFast_sound m5i_br_chk_2456 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2457 (by omega) (by omega))))
                  else
                    (if h : i < 45008 then (if h : i < 44968 then checkRangeFast_sound m5i_br_chk_2458 (by omega) (by omega) else (if h : i < 44991 then checkRangeFast_sound m5i_br_chk_2459 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2460 (by omega) (by omega))) else (if h : i < 45018 then checkRangeFast_sound m5i_br_chk_2461 (by omega) (by omega) else (if h : i < 45039 then checkRangeFast_sound m5i_br_chk_2462 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2463 (by omega) (by omega))))
                else
                  if h : i < 45125 then
                    (if h : i < 45084 then (if h : i < 45062 then checkRangeFast_sound m5i_br_chk_2464 (by omega) (by omega) else (if h : i < 45073 then checkRangeFast_sound m5i_br_chk_2465 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2466 (by omega) (by omega))) else (if h : i < 45092 then checkRangeFast_sound m5i_br_chk_2467 (by omega) (by omega) else (if h : i < 45112 then checkRangeFast_sound m5i_br_chk_2468 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2469 (by omega) (by omega))))
                  else
                    (if h : i < 45157 then (if h : i < 45134 then checkRangeFast_sound m5i_br_chk_2470 (by omega) (by omega) else (if h : i < 45142 then checkRangeFast_sound m5i_br_chk_2471 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2472 (by omega) (by omega))) else (if h : i < 45165 then checkRangeFast_sound m5i_br_chk_2473 (by omega) (by omega) else (if h : i < 45180 then checkRangeFast_sound m5i_br_chk_2474 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2475 (by omega) (by omega))))
        else
          if h : i < 46524 then
            if h : i < 45909 then
              if h : i < 45524 then
                if h : i < 45315 then
                  if h : i < 45242 then
                    (if h : i < 45211 then (if h : i < 45202 then checkRangeFast_sound m5i_br_chk_2476 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2477 (by omega) (by omega)) else (if h : i < 45219 then checkRangeFast_sound m5i_br_chk_2478 (by omega) (by omega) else (if h : i < 45234 then checkRangeFast_sound m5i_br_chk_2479 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2480 (by omega) (by omega))))
                  else
                    (if h : i < 45286 then (if h : i < 45263 then checkRangeFast_sound m5i_br_chk_2481 (by omega) (by omega) else (if h : i < 45271 then checkRangeFast_sound m5i_br_chk_2482 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2483 (by omega) (by omega))) else (if h : i < 45296 then checkRangeFast_sound m5i_br_chk_2484 (by omega) (by omega) else (if h : i < 45307 then checkRangeFast_sound m5i_br_chk_2485 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2486 (by omega) (by omega))))
                else
                  if h : i < 45410 then
                    (if h : i < 45342 then (if h : i < 45326 then checkRangeFast_sound m5i_br_chk_2487 (by omega) (by omega) else (if h : i < 45334 then checkRangeFast_sound m5i_br_chk_2488 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2489 (by omega) (by omega))) else (if h : i < 45365 then checkRangeFast_sound m5i_br_chk_2490 (by omega) (by omega) else (if h : i < 45389 then checkRangeFast_sound m5i_br_chk_2491 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2492 (by omega) (by omega))))
                  else
                    (if h : i < 45466 then (if h : i < 45423 then checkRangeFast_sound m5i_br_chk_2493 (by omega) (by omega) else (if h : i < 45443 then checkRangeFast_sound m5i_br_chk_2494 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2495 (by omega) (by omega))) else (if h : i < 45487 then checkRangeFast_sound m5i_br_chk_2496 (by omega) (by omega) else (if h : i < 45502 then checkRangeFast_sound m5i_br_chk_2497 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2498 (by omega) (by omega))))
              else
                if h : i < 45742 then
                  if h : i < 45634 then
                    (if h : i < 45574 then (if h : i < 45538 then checkRangeFast_sound m5i_br_chk_2499 (by omega) (by omega) else (if h : i < 45559 then checkRangeFast_sound m5i_br_chk_2500 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2501 (by omega) (by omega))) else (if h : i < 45597 then checkRangeFast_sound m5i_br_chk_2502 (by omega) (by omega) else (if h : i < 45611 then checkRangeFast_sound m5i_br_chk_2503 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2504 (by omega) (by omega))))
                  else
                    (if h : i < 45686 then (if h : i < 45652 then checkRangeFast_sound m5i_br_chk_2505 (by omega) (by omega) else (if h : i < 45668 then checkRangeFast_sound m5i_br_chk_2506 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2507 (by omega) (by omega))) else (if h : i < 45701 then checkRangeFast_sound m5i_br_chk_2508 (by omega) (by omega) else (if h : i < 45725 then checkRangeFast_sound m5i_br_chk_2509 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2510 (by omega) (by omega))))
                else
                  if h : i < 45836 then
                    (if h : i < 45786 then (if h : i < 45754 then checkRangeFast_sound m5i_br_chk_2511 (by omega) (by omega) else (if h : i < 45778 then checkRangeFast_sound m5i_br_chk_2512 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2513 (by omega) (by omega))) else (if h : i < 45804 then checkRangeFast_sound m5i_br_chk_2514 (by omega) (by omega) else (if h : i < 45827 then checkRangeFast_sound m5i_br_chk_2515 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2516 (by omega) (by omega))))
                  else
                    (if h : i < 45874 then (if h : i < 45844 then checkRangeFast_sound m5i_br_chk_2517 (by omega) (by omega) else (if h : i < 45859 then checkRangeFast_sound m5i_br_chk_2518 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2519 (by omega) (by omega))) else (if h : i < 45882 then checkRangeFast_sound m5i_br_chk_2520 (by omega) (by omega) else (if h : i < 45890 then checkRangeFast_sound m5i_br_chk_2521 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2522 (by omega) (by omega))))
            else
              if h : i < 46245 then
                if h : i < 46075 then
                  if h : i < 45996 then
                    (if h : i < 45940 then (if h : i < 45924 then checkRangeFast_sound m5i_br_chk_2523 (by omega) (by omega) else (if h : i < 45932 then checkRangeFast_sound m5i_br_chk_2524 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2525 (by omega) (by omega))) else (if h : i < 45964 then checkRangeFast_sound m5i_br_chk_2526 (by omega) (by omega) else (if h : i < 45986 then checkRangeFast_sound m5i_br_chk_2527 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2528 (by omega) (by omega))))
                  else
                    (if h : i < 46043 then (if h : i < 46014 then checkRangeFast_sound m5i_br_chk_2529 (by omega) (by omega) else (if h : i < 46027 then checkRangeFast_sound m5i_br_chk_2530 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2531 (by omega) (by omega))) else (if h : i < 46055 then checkRangeFast_sound m5i_br_chk_2532 (by omega) (by omega) else (if h : i < 46063 then checkRangeFast_sound m5i_br_chk_2533 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2534 (by omega) (by omega))))
                else
                  if h : i < 46156 then
                    (if h : i < 46116 then (if h : i < 46086 then checkRangeFast_sound m5i_br_chk_2535 (by omega) (by omega) else (if h : i < 46094 then checkRangeFast_sound m5i_br_chk_2536 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2537 (by omega) (by omega))) else (if h : i < 46124 then checkRangeFast_sound m5i_br_chk_2538 (by omega) (by omega) else (if h : i < 46132 then checkRangeFast_sound m5i_br_chk_2539 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2540 (by omega) (by omega))))
                  else
                    (if h : i < 46198 then (if h : i < 46169 then checkRangeFast_sound m5i_br_chk_2541 (by omega) (by omega) else (if h : i < 46190 then checkRangeFast_sound m5i_br_chk_2542 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2543 (by omega) (by omega))) else (if h : i < 46220 then checkRangeFast_sound m5i_br_chk_2544 (by omega) (by omega) else (if h : i < 46235 then checkRangeFast_sound m5i_br_chk_2545 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2546 (by omega) (by omega))))
              else
                if h : i < 46388 then
                  if h : i < 46318 then
                    (if h : i < 46289 then (if h : i < 46262 then checkRangeFast_sound m5i_br_chk_2547 (by omega) (by omega) else (if h : i < 46274 then checkRangeFast_sound m5i_br_chk_2548 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2549 (by omega) (by omega))) else (if h : i < 46297 then checkRangeFast_sound m5i_br_chk_2550 (by omega) (by omega) else (if h : i < 46310 then checkRangeFast_sound m5i_br_chk_2551 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2552 (by omega) (by omega))))
                  else
                    (if h : i < 46357 then (if h : i < 46332 then checkRangeFast_sound m5i_br_chk_2553 (by omega) (by omega) else (if h : i < 46345 then checkRangeFast_sound m5i_br_chk_2554 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2555 (by omega) (by omega))) else (if h : i < 46365 then checkRangeFast_sound m5i_br_chk_2556 (by omega) (by omega) else (if h : i < 46373 then checkRangeFast_sound m5i_br_chk_2557 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2558 (by omega) (by omega))))
                else
                  if h : i < 46449 then
                    (if h : i < 46418 then (if h : i < 46396 then checkRangeFast_sound m5i_br_chk_2559 (by omega) (by omega) else (if h : i < 46410 then checkRangeFast_sound m5i_br_chk_2560 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2561 (by omega) (by omega))) else (if h : i < 46431 then checkRangeFast_sound m5i_br_chk_2562 (by omega) (by omega) else (if h : i < 46441 then checkRangeFast_sound m5i_br_chk_2563 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2564 (by omega) (by omega))))
                  else
                    (if h : i < 46493 then (if h : i < 46464 then checkRangeFast_sound m5i_br_chk_2565 (by omega) (by omega) else (if h : i < 46472 then checkRangeFast_sound m5i_br_chk_2566 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2567 (by omega) (by omega))) else (if h : i < 46501 then checkRangeFast_sound m5i_br_chk_2568 (by omega) (by omega) else (if h : i < 46514 then checkRangeFast_sound m5i_br_chk_2569 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2570 (by omega) (by omega))))
          else
            if h : i < 47262 then
              if h : i < 46911 then
                if h : i < 46700 then
                  if h : i < 46592 then
                    (if h : i < 46551 then (if h : i < 46533 then checkRangeFast_sound m5i_br_chk_2571 (by omega) (by omega) else (if h : i < 46543 then checkRangeFast_sound m5i_br_chk_2572 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2573 (by omega) (by omega))) else (if h : i < 46562 then checkRangeFast_sound m5i_br_chk_2574 (by omega) (by omega) else (if h : i < 46570 then checkRangeFast_sound m5i_br_chk_2575 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2576 (by omega) (by omega))))
                  else
                    (if h : i < 46650 then (if h : i < 46614 then checkRangeFast_sound m5i_br_chk_2577 (by omega) (by omega) else (if h : i < 46636 then checkRangeFast_sound m5i_br_chk_2578 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2579 (by omega) (by omega))) else (if h : i < 46665 then checkRangeFast_sound m5i_br_chk_2580 (by omega) (by omega) else (if h : i < 46680 then checkRangeFast_sound m5i_br_chk_2581 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2582 (by omega) (by omega))))
                else
                  if h : i < 46804 then
                    (if h : i < 46757 then (if h : i < 46720 then checkRangeFast_sound m5i_br_chk_2583 (by omega) (by omega) else (if h : i < 46734 then checkRangeFast_sound m5i_br_chk_2584 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2585 (by omega) (by omega))) else (if h : i < 46775 then checkRangeFast_sound m5i_br_chk_2586 (by omega) (by omega) else (if h : i < 46789 then checkRangeFast_sound m5i_br_chk_2587 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2588 (by omega) (by omega))))
                  else
                    (if h : i < 46862 then (if h : i < 46826 then checkRangeFast_sound m5i_br_chk_2589 (by omega) (by omega) else (if h : i < 46841 then checkRangeFast_sound m5i_br_chk_2590 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2591 (by omega) (by omega))) else (if h : i < 46877 then checkRangeFast_sound m5i_br_chk_2592 (by omega) (by omega) else (if h : i < 46895 then checkRangeFast_sound m5i_br_chk_2593 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2594 (by omega) (by omega))))
              else
                if h : i < 47103 then
                  if h : i < 47017 then
                    (if h : i < 46969 then (if h : i < 46928 then checkRangeFast_sound m5i_br_chk_2595 (by omega) (by omega) else (if h : i < 46952 then checkRangeFast_sound m5i_br_chk_2596 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2597 (by omega) (by omega))) else (if h : i < 46983 then checkRangeFast_sound m5i_br_chk_2598 (by omega) (by omega) else (if h : i < 47007 then checkRangeFast_sound m5i_br_chk_2599 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2600 (by omega) (by omega))))
                  else
                    (if h : i < 47067 then (if h : i < 47034 then checkRangeFast_sound m5i_br_chk_2601 (by omega) (by omega) else (if h : i < 47057 then checkRangeFast_sound m5i_br_chk_2602 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2603 (by omega) (by omega))) else (if h : i < 47075 then checkRangeFast_sound m5i_br_chk_2604 (by omega) (by omega) else (if h : i < 47090 then checkRangeFast_sound m5i_br_chk_2605 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2606 (by omega) (by omega))))
                else
                  if h : i < 47168 then
                    (if h : i < 47136 then (if h : i < 47112 then checkRangeFast_sound m5i_br_chk_2607 (by omega) (by omega) else (if h : i < 47120 then checkRangeFast_sound m5i_br_chk_2608 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2609 (by omega) (by omega))) else (if h : i < 47152 then checkRangeFast_sound m5i_br_chk_2610 (by omega) (by omega) else (if h : i < 47160 then checkRangeFast_sound m5i_br_chk_2611 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2612 (by omega) (by omega))))
                  else
                    (if h : i < 47224 then (if h : i < 47191 then checkRangeFast_sound m5i_br_chk_2613 (by omega) (by omega) else (if h : i < 47213 then checkRangeFast_sound m5i_br_chk_2614 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2615 (by omega) (by omega))) else (if h : i < 47232 then checkRangeFast_sound m5i_br_chk_2616 (by omega) (by omega) else (if h : i < 47254 then checkRangeFast_sound m5i_br_chk_2617 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2618 (by omega) (by omega))))
            else
              if h : i < 47494 then
                if h : i < 47398 then
                  if h : i < 47337 then
                    (if h : i < 47297 then (if h : i < 47281 then checkRangeFast_sound m5i_br_chk_2619 (by omega) (by omega) else (if h : i < 47289 then checkRangeFast_sound m5i_br_chk_2620 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2621 (by omega) (by omega))) else (if h : i < 47312 then checkRangeFast_sound m5i_br_chk_2622 (by omega) (by omega) else (if h : i < 47320 then checkRangeFast_sound m5i_br_chk_2623 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2624 (by omega) (by omega))))
                  else
                    (if h : i < 47374 then (if h : i < 47349 then checkRangeFast_sound m5i_br_chk_2625 (by omega) (by omega) else (if h : i < 47357 then checkRangeFast_sound m5i_br_chk_2626 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2627 (by omega) (by omega))) else (if h : i < 47382 then checkRangeFast_sound m5i_br_chk_2628 (by omega) (by omega) else (if h : i < 47390 then checkRangeFast_sound m5i_br_chk_2629 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2630 (by omega) (by omega))))
                else
                  if h : i < 47446 then
                    (if h : i < 47422 then (if h : i < 47406 then checkRangeFast_sound m5i_br_chk_2631 (by omega) (by omega) else (if h : i < 47414 then checkRangeFast_sound m5i_br_chk_2632 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2633 (by omega) (by omega))) else (if h : i < 47430 then checkRangeFast_sound m5i_br_chk_2634 (by omega) (by omega) else (if h : i < 47438 then checkRangeFast_sound m5i_br_chk_2635 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2636 (by omega) (by omega))))
                  else
                    (if h : i < 47470 then (if h : i < 47454 then checkRangeFast_sound m5i_br_chk_2637 (by omega) (by omega) else (if h : i < 47462 then checkRangeFast_sound m5i_br_chk_2638 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2639 (by omega) (by omega))) else (if h : i < 47478 then checkRangeFast_sound m5i_br_chk_2640 (by omega) (by omega) else (if h : i < 47486 then checkRangeFast_sound m5i_br_chk_2641 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2642 (by omega) (by omega))))
              else
                if h : i < 47590 then
                  if h : i < 47542 then
                    (if h : i < 47518 then (if h : i < 47502 then checkRangeFast_sound m5i_br_chk_2643 (by omega) (by omega) else (if h : i < 47510 then checkRangeFast_sound m5i_br_chk_2644 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2645 (by omega) (by omega))) else (if h : i < 47526 then checkRangeFast_sound m5i_br_chk_2646 (by omega) (by omega) else (if h : i < 47534 then checkRangeFast_sound m5i_br_chk_2647 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2648 (by omega) (by omega))))
                  else
                    (if h : i < 47566 then (if h : i < 47550 then checkRangeFast_sound m5i_br_chk_2649 (by omega) (by omega) else (if h : i < 47558 then checkRangeFast_sound m5i_br_chk_2650 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2651 (by omega) (by omega))) else (if h : i < 47574 then checkRangeFast_sound m5i_br_chk_2652 (by omega) (by omega) else (if h : i < 47582 then checkRangeFast_sound m5i_br_chk_2653 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2654 (by omega) (by omega))))
                else
                  if h : i < 47638 then
                    (if h : i < 47614 then (if h : i < 47598 then checkRangeFast_sound m5i_br_chk_2655 (by omega) (by omega) else (if h : i < 47606 then checkRangeFast_sound m5i_br_chk_2656 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2657 (by omega) (by omega))) else (if h : i < 47622 then checkRangeFast_sound m5i_br_chk_2658 (by omega) (by omega) else (if h : i < 47630 then checkRangeFast_sound m5i_br_chk_2659 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2660 (by omega) (by omega))))
                  else
                    (if h : i < 47662 then (if h : i < 47646 then checkRangeFast_sound m5i_br_chk_2661 (by omega) (by omega) else (if h : i < 47654 then checkRangeFast_sound m5i_br_chk_2662 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2663 (by omega) (by omega))) else (if h : i < 47670 then checkRangeFast_sound m5i_br_chk_2664 (by omega) (by omega) else (if h : i < 47678 then checkRangeFast_sound m5i_br_chk_2665 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2666 (by omega) (by omega))))
      else
        if h : i < 49206 then
          if h : i < 48446 then
            if h : i < 48062 then
              if h : i < 47870 then
                if h : i < 47774 then
                  if h : i < 47726 then
                    (if h : i < 47702 then (if h : i < 47694 then checkRangeFast_sound m5i_br_chk_2667 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2668 (by omega) (by omega)) else (if h : i < 47710 then checkRangeFast_sound m5i_br_chk_2669 (by omega) (by omega) else (if h : i < 47718 then checkRangeFast_sound m5i_br_chk_2670 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2671 (by omega) (by omega))))
                  else
                    (if h : i < 47750 then (if h : i < 47734 then checkRangeFast_sound m5i_br_chk_2672 (by omega) (by omega) else (if h : i < 47742 then checkRangeFast_sound m5i_br_chk_2673 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2674 (by omega) (by omega))) else (if h : i < 47758 then checkRangeFast_sound m5i_br_chk_2675 (by omega) (by omega) else (if h : i < 47766 then checkRangeFast_sound m5i_br_chk_2676 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2677 (by omega) (by omega))))
                else
                  if h : i < 47822 then
                    (if h : i < 47798 then (if h : i < 47782 then checkRangeFast_sound m5i_br_chk_2678 (by omega) (by omega) else (if h : i < 47790 then checkRangeFast_sound m5i_br_chk_2679 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2680 (by omega) (by omega))) else (if h : i < 47806 then checkRangeFast_sound m5i_br_chk_2681 (by omega) (by omega) else (if h : i < 47814 then checkRangeFast_sound m5i_br_chk_2682 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2683 (by omega) (by omega))))
                  else
                    (if h : i < 47846 then (if h : i < 47830 then checkRangeFast_sound m5i_br_chk_2684 (by omega) (by omega) else (if h : i < 47838 then checkRangeFast_sound m5i_br_chk_2685 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2686 (by omega) (by omega))) else (if h : i < 47854 then checkRangeFast_sound m5i_br_chk_2687 (by omega) (by omega) else (if h : i < 47862 then checkRangeFast_sound m5i_br_chk_2688 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2689 (by omega) (by omega))))
              else
                if h : i < 47966 then
                  if h : i < 47918 then
                    (if h : i < 47894 then (if h : i < 47878 then checkRangeFast_sound m5i_br_chk_2690 (by omega) (by omega) else (if h : i < 47886 then checkRangeFast_sound m5i_br_chk_2691 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2692 (by omega) (by omega))) else (if h : i < 47902 then checkRangeFast_sound m5i_br_chk_2693 (by omega) (by omega) else (if h : i < 47910 then checkRangeFast_sound m5i_br_chk_2694 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2695 (by omega) (by omega))))
                  else
                    (if h : i < 47942 then (if h : i < 47926 then checkRangeFast_sound m5i_br_chk_2696 (by omega) (by omega) else (if h : i < 47934 then checkRangeFast_sound m5i_br_chk_2697 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2698 (by omega) (by omega))) else (if h : i < 47950 then checkRangeFast_sound m5i_br_chk_2699 (by omega) (by omega) else (if h : i < 47958 then checkRangeFast_sound m5i_br_chk_2700 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2701 (by omega) (by omega))))
                else
                  if h : i < 48014 then
                    (if h : i < 47990 then (if h : i < 47974 then checkRangeFast_sound m5i_br_chk_2702 (by omega) (by omega) else (if h : i < 47982 then checkRangeFast_sound m5i_br_chk_2703 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2704 (by omega) (by omega))) else (if h : i < 47998 then checkRangeFast_sound m5i_br_chk_2705 (by omega) (by omega) else (if h : i < 48006 then checkRangeFast_sound m5i_br_chk_2706 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2707 (by omega) (by omega))))
                  else
                    (if h : i < 48038 then (if h : i < 48022 then checkRangeFast_sound m5i_br_chk_2708 (by omega) (by omega) else (if h : i < 48030 then checkRangeFast_sound m5i_br_chk_2709 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2710 (by omega) (by omega))) else (if h : i < 48046 then checkRangeFast_sound m5i_br_chk_2711 (by omega) (by omega) else (if h : i < 48054 then checkRangeFast_sound m5i_br_chk_2712 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2713 (by omega) (by omega))))
            else
              if h : i < 48254 then
                if h : i < 48158 then
                  if h : i < 48110 then
                    (if h : i < 48086 then (if h : i < 48070 then checkRangeFast_sound m5i_br_chk_2714 (by omega) (by omega) else (if h : i < 48078 then checkRangeFast_sound m5i_br_chk_2715 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2716 (by omega) (by omega))) else (if h : i < 48094 then checkRangeFast_sound m5i_br_chk_2717 (by omega) (by omega) else (if h : i < 48102 then checkRangeFast_sound m5i_br_chk_2718 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2719 (by omega) (by omega))))
                  else
                    (if h : i < 48134 then (if h : i < 48118 then checkRangeFast_sound m5i_br_chk_2720 (by omega) (by omega) else (if h : i < 48126 then checkRangeFast_sound m5i_br_chk_2721 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2722 (by omega) (by omega))) else (if h : i < 48142 then checkRangeFast_sound m5i_br_chk_2723 (by omega) (by omega) else (if h : i < 48150 then checkRangeFast_sound m5i_br_chk_2724 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2725 (by omega) (by omega))))
                else
                  if h : i < 48206 then
                    (if h : i < 48182 then (if h : i < 48166 then checkRangeFast_sound m5i_br_chk_2726 (by omega) (by omega) else (if h : i < 48174 then checkRangeFast_sound m5i_br_chk_2727 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2728 (by omega) (by omega))) else (if h : i < 48190 then checkRangeFast_sound m5i_br_chk_2729 (by omega) (by omega) else (if h : i < 48198 then checkRangeFast_sound m5i_br_chk_2730 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2731 (by omega) (by omega))))
                  else
                    (if h : i < 48230 then (if h : i < 48214 then checkRangeFast_sound m5i_br_chk_2732 (by omega) (by omega) else (if h : i < 48222 then checkRangeFast_sound m5i_br_chk_2733 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2734 (by omega) (by omega))) else (if h : i < 48238 then checkRangeFast_sound m5i_br_chk_2735 (by omega) (by omega) else (if h : i < 48246 then checkRangeFast_sound m5i_br_chk_2736 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2737 (by omega) (by omega))))
              else
                if h : i < 48350 then
                  if h : i < 48302 then
                    (if h : i < 48278 then (if h : i < 48262 then checkRangeFast_sound m5i_br_chk_2738 (by omega) (by omega) else (if h : i < 48270 then checkRangeFast_sound m5i_br_chk_2739 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2740 (by omega) (by omega))) else (if h : i < 48286 then checkRangeFast_sound m5i_br_chk_2741 (by omega) (by omega) else (if h : i < 48294 then checkRangeFast_sound m5i_br_chk_2742 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2743 (by omega) (by omega))))
                  else
                    (if h : i < 48326 then (if h : i < 48310 then checkRangeFast_sound m5i_br_chk_2744 (by omega) (by omega) else (if h : i < 48318 then checkRangeFast_sound m5i_br_chk_2745 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2746 (by omega) (by omega))) else (if h : i < 48334 then checkRangeFast_sound m5i_br_chk_2747 (by omega) (by omega) else (if h : i < 48342 then checkRangeFast_sound m5i_br_chk_2748 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2749 (by omega) (by omega))))
                else
                  if h : i < 48398 then
                    (if h : i < 48374 then (if h : i < 48358 then checkRangeFast_sound m5i_br_chk_2750 (by omega) (by omega) else (if h : i < 48366 then checkRangeFast_sound m5i_br_chk_2751 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2752 (by omega) (by omega))) else (if h : i < 48382 then checkRangeFast_sound m5i_br_chk_2753 (by omega) (by omega) else (if h : i < 48390 then checkRangeFast_sound m5i_br_chk_2754 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2755 (by omega) (by omega))))
                  else
                    (if h : i < 48422 then (if h : i < 48406 then checkRangeFast_sound m5i_br_chk_2756 (by omega) (by omega) else (if h : i < 48414 then checkRangeFast_sound m5i_br_chk_2757 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2758 (by omega) (by omega))) else (if h : i < 48430 then checkRangeFast_sound m5i_br_chk_2759 (by omega) (by omega) else (if h : i < 48438 then checkRangeFast_sound m5i_br_chk_2760 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2761 (by omega) (by omega))))
          else
            if h : i < 48822 then
              if h : i < 48630 then
                if h : i < 48534 then
                  if h : i < 48486 then
                    (if h : i < 48462 then (if h : i < 48454 then checkRangeFast_sound m5i_br_chk_2762 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2763 (by omega) (by omega)) else (if h : i < 48470 then checkRangeFast_sound m5i_br_chk_2764 (by omega) (by omega) else (if h : i < 48478 then checkRangeFast_sound m5i_br_chk_2765 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2766 (by omega) (by omega))))
                  else
                    (if h : i < 48510 then (if h : i < 48494 then checkRangeFast_sound m5i_br_chk_2767 (by omega) (by omega) else (if h : i < 48502 then checkRangeFast_sound m5i_br_chk_2768 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2769 (by omega) (by omega))) else (if h : i < 48518 then checkRangeFast_sound m5i_br_chk_2770 (by omega) (by omega) else (if h : i < 48526 then checkRangeFast_sound m5i_br_chk_2771 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2772 (by omega) (by omega))))
                else
                  if h : i < 48582 then
                    (if h : i < 48558 then (if h : i < 48542 then checkRangeFast_sound m5i_br_chk_2773 (by omega) (by omega) else (if h : i < 48550 then checkRangeFast_sound m5i_br_chk_2774 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2775 (by omega) (by omega))) else (if h : i < 48566 then checkRangeFast_sound m5i_br_chk_2776 (by omega) (by omega) else (if h : i < 48574 then checkRangeFast_sound m5i_br_chk_2777 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2778 (by omega) (by omega))))
                  else
                    (if h : i < 48606 then (if h : i < 48590 then checkRangeFast_sound m5i_br_chk_2779 (by omega) (by omega) else (if h : i < 48598 then checkRangeFast_sound m5i_br_chk_2780 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2781 (by omega) (by omega))) else (if h : i < 48614 then checkRangeFast_sound m5i_br_chk_2782 (by omega) (by omega) else (if h : i < 48622 then checkRangeFast_sound m5i_br_chk_2783 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2784 (by omega) (by omega))))
              else
                if h : i < 48726 then
                  if h : i < 48678 then
                    (if h : i < 48654 then (if h : i < 48638 then checkRangeFast_sound m5i_br_chk_2785 (by omega) (by omega) else (if h : i < 48646 then checkRangeFast_sound m5i_br_chk_2786 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2787 (by omega) (by omega))) else (if h : i < 48662 then checkRangeFast_sound m5i_br_chk_2788 (by omega) (by omega) else (if h : i < 48670 then checkRangeFast_sound m5i_br_chk_2789 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2790 (by omega) (by omega))))
                  else
                    (if h : i < 48702 then (if h : i < 48686 then checkRangeFast_sound m5i_br_chk_2791 (by omega) (by omega) else (if h : i < 48694 then checkRangeFast_sound m5i_br_chk_2792 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2793 (by omega) (by omega))) else (if h : i < 48710 then checkRangeFast_sound m5i_br_chk_2794 (by omega) (by omega) else (if h : i < 48718 then checkRangeFast_sound m5i_br_chk_2795 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2796 (by omega) (by omega))))
                else
                  if h : i < 48774 then
                    (if h : i < 48750 then (if h : i < 48734 then checkRangeFast_sound m5i_br_chk_2797 (by omega) (by omega) else (if h : i < 48742 then checkRangeFast_sound m5i_br_chk_2798 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2799 (by omega) (by omega))) else (if h : i < 48758 then checkRangeFast_sound m5i_br_chk_2800 (by omega) (by omega) else (if h : i < 48766 then checkRangeFast_sound m5i_br_chk_2801 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2802 (by omega) (by omega))))
                  else
                    (if h : i < 48798 then (if h : i < 48782 then checkRangeFast_sound m5i_br_chk_2803 (by omega) (by omega) else (if h : i < 48790 then checkRangeFast_sound m5i_br_chk_2804 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2805 (by omega) (by omega))) else (if h : i < 48806 then checkRangeFast_sound m5i_br_chk_2806 (by omega) (by omega) else (if h : i < 48814 then checkRangeFast_sound m5i_br_chk_2807 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2808 (by omega) (by omega))))
            else
              if h : i < 49014 then
                if h : i < 48918 then
                  if h : i < 48870 then
                    (if h : i < 48846 then (if h : i < 48830 then checkRangeFast_sound m5i_br_chk_2809 (by omega) (by omega) else (if h : i < 48838 then checkRangeFast_sound m5i_br_chk_2810 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2811 (by omega) (by omega))) else (if h : i < 48854 then checkRangeFast_sound m5i_br_chk_2812 (by omega) (by omega) else (if h : i < 48862 then checkRangeFast_sound m5i_br_chk_2813 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2814 (by omega) (by omega))))
                  else
                    (if h : i < 48894 then (if h : i < 48878 then checkRangeFast_sound m5i_br_chk_2815 (by omega) (by omega) else (if h : i < 48886 then checkRangeFast_sound m5i_br_chk_2816 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2817 (by omega) (by omega))) else (if h : i < 48902 then checkRangeFast_sound m5i_br_chk_2818 (by omega) (by omega) else (if h : i < 48910 then checkRangeFast_sound m5i_br_chk_2819 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2820 (by omega) (by omega))))
                else
                  if h : i < 48966 then
                    (if h : i < 48942 then (if h : i < 48926 then checkRangeFast_sound m5i_br_chk_2821 (by omega) (by omega) else (if h : i < 48934 then checkRangeFast_sound m5i_br_chk_2822 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2823 (by omega) (by omega))) else (if h : i < 48950 then checkRangeFast_sound m5i_br_chk_2824 (by omega) (by omega) else (if h : i < 48958 then checkRangeFast_sound m5i_br_chk_2825 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2826 (by omega) (by omega))))
                  else
                    (if h : i < 48990 then (if h : i < 48974 then checkRangeFast_sound m5i_br_chk_2827 (by omega) (by omega) else (if h : i < 48982 then checkRangeFast_sound m5i_br_chk_2828 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2829 (by omega) (by omega))) else (if h : i < 48998 then checkRangeFast_sound m5i_br_chk_2830 (by omega) (by omega) else (if h : i < 49006 then checkRangeFast_sound m5i_br_chk_2831 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2832 (by omega) (by omega))))
              else
                if h : i < 49110 then
                  if h : i < 49062 then
                    (if h : i < 49038 then (if h : i < 49022 then checkRangeFast_sound m5i_br_chk_2833 (by omega) (by omega) else (if h : i < 49030 then checkRangeFast_sound m5i_br_chk_2834 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2835 (by omega) (by omega))) else (if h : i < 49046 then checkRangeFast_sound m5i_br_chk_2836 (by omega) (by omega) else (if h : i < 49054 then checkRangeFast_sound m5i_br_chk_2837 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2838 (by omega) (by omega))))
                  else
                    (if h : i < 49086 then (if h : i < 49070 then checkRangeFast_sound m5i_br_chk_2839 (by omega) (by omega) else (if h : i < 49078 then checkRangeFast_sound m5i_br_chk_2840 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2841 (by omega) (by omega))) else (if h : i < 49094 then checkRangeFast_sound m5i_br_chk_2842 (by omega) (by omega) else (if h : i < 49102 then checkRangeFast_sound m5i_br_chk_2843 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2844 (by omega) (by omega))))
                else
                  if h : i < 49158 then
                    (if h : i < 49134 then (if h : i < 49118 then checkRangeFast_sound m5i_br_chk_2845 (by omega) (by omega) else (if h : i < 49126 then checkRangeFast_sound m5i_br_chk_2846 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2847 (by omega) (by omega))) else (if h : i < 49142 then checkRangeFast_sound m5i_br_chk_2848 (by omega) (by omega) else (if h : i < 49150 then checkRangeFast_sound m5i_br_chk_2849 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2850 (by omega) (by omega))))
                  else
                    (if h : i < 49182 then (if h : i < 49166 then checkRangeFast_sound m5i_br_chk_2851 (by omega) (by omega) else (if h : i < 49174 then checkRangeFast_sound m5i_br_chk_2852 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2853 (by omega) (by omega))) else (if h : i < 49190 then checkRangeFast_sound m5i_br_chk_2854 (by omega) (by omega) else (if h : i < 49198 then checkRangeFast_sound m5i_br_chk_2855 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2856 (by omega) (by omega))))
        else
          if h : i < 49966 then
            if h : i < 49582 then
              if h : i < 49390 then
                if h : i < 49294 then
                  if h : i < 49246 then
                    (if h : i < 49222 then (if h : i < 49214 then checkRangeFast_sound m5i_br_chk_2857 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2858 (by omega) (by omega)) else (if h : i < 49230 then checkRangeFast_sound m5i_br_chk_2859 (by omega) (by omega) else (if h : i < 49238 then checkRangeFast_sound m5i_br_chk_2860 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2861 (by omega) (by omega))))
                  else
                    (if h : i < 49270 then (if h : i < 49254 then checkRangeFast_sound m5i_br_chk_2862 (by omega) (by omega) else (if h : i < 49262 then checkRangeFast_sound m5i_br_chk_2863 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2864 (by omega) (by omega))) else (if h : i < 49278 then checkRangeFast_sound m5i_br_chk_2865 (by omega) (by omega) else (if h : i < 49286 then checkRangeFast_sound m5i_br_chk_2866 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2867 (by omega) (by omega))))
                else
                  if h : i < 49342 then
                    (if h : i < 49318 then (if h : i < 49302 then checkRangeFast_sound m5i_br_chk_2868 (by omega) (by omega) else (if h : i < 49310 then checkRangeFast_sound m5i_br_chk_2869 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2870 (by omega) (by omega))) else (if h : i < 49326 then checkRangeFast_sound m5i_br_chk_2871 (by omega) (by omega) else (if h : i < 49334 then checkRangeFast_sound m5i_br_chk_2872 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2873 (by omega) (by omega))))
                  else
                    (if h : i < 49366 then (if h : i < 49350 then checkRangeFast_sound m5i_br_chk_2874 (by omega) (by omega) else (if h : i < 49358 then checkRangeFast_sound m5i_br_chk_2875 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2876 (by omega) (by omega))) else (if h : i < 49374 then checkRangeFast_sound m5i_br_chk_2877 (by omega) (by omega) else (if h : i < 49382 then checkRangeFast_sound m5i_br_chk_2878 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2879 (by omega) (by omega))))
              else
                if h : i < 49486 then
                  if h : i < 49438 then
                    (if h : i < 49414 then (if h : i < 49398 then checkRangeFast_sound m5i_br_chk_2880 (by omega) (by omega) else (if h : i < 49406 then checkRangeFast_sound m5i_br_chk_2881 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2882 (by omega) (by omega))) else (if h : i < 49422 then checkRangeFast_sound m5i_br_chk_2883 (by omega) (by omega) else (if h : i < 49430 then checkRangeFast_sound m5i_br_chk_2884 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2885 (by omega) (by omega))))
                  else
                    (if h : i < 49462 then (if h : i < 49446 then checkRangeFast_sound m5i_br_chk_2886 (by omega) (by omega) else (if h : i < 49454 then checkRangeFast_sound m5i_br_chk_2887 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2888 (by omega) (by omega))) else (if h : i < 49470 then checkRangeFast_sound m5i_br_chk_2889 (by omega) (by omega) else (if h : i < 49478 then checkRangeFast_sound m5i_br_chk_2890 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2891 (by omega) (by omega))))
                else
                  if h : i < 49534 then
                    (if h : i < 49510 then (if h : i < 49494 then checkRangeFast_sound m5i_br_chk_2892 (by omega) (by omega) else (if h : i < 49502 then checkRangeFast_sound m5i_br_chk_2893 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2894 (by omega) (by omega))) else (if h : i < 49518 then checkRangeFast_sound m5i_br_chk_2895 (by omega) (by omega) else (if h : i < 49526 then checkRangeFast_sound m5i_br_chk_2896 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2897 (by omega) (by omega))))
                  else
                    (if h : i < 49558 then (if h : i < 49542 then checkRangeFast_sound m5i_br_chk_2898 (by omega) (by omega) else (if h : i < 49550 then checkRangeFast_sound m5i_br_chk_2899 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2900 (by omega) (by omega))) else (if h : i < 49566 then checkRangeFast_sound m5i_br_chk_2901 (by omega) (by omega) else (if h : i < 49574 then checkRangeFast_sound m5i_br_chk_2902 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2903 (by omega) (by omega))))
            else
              if h : i < 49774 then
                if h : i < 49678 then
                  if h : i < 49630 then
                    (if h : i < 49606 then (if h : i < 49590 then checkRangeFast_sound m5i_br_chk_2904 (by omega) (by omega) else (if h : i < 49598 then checkRangeFast_sound m5i_br_chk_2905 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2906 (by omega) (by omega))) else (if h : i < 49614 then checkRangeFast_sound m5i_br_chk_2907 (by omega) (by omega) else (if h : i < 49622 then checkRangeFast_sound m5i_br_chk_2908 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2909 (by omega) (by omega))))
                  else
                    (if h : i < 49654 then (if h : i < 49638 then checkRangeFast_sound m5i_br_chk_2910 (by omega) (by omega) else (if h : i < 49646 then checkRangeFast_sound m5i_br_chk_2911 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2912 (by omega) (by omega))) else (if h : i < 49662 then checkRangeFast_sound m5i_br_chk_2913 (by omega) (by omega) else (if h : i < 49670 then checkRangeFast_sound m5i_br_chk_2914 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2915 (by omega) (by omega))))
                else
                  if h : i < 49726 then
                    (if h : i < 49702 then (if h : i < 49686 then checkRangeFast_sound m5i_br_chk_2916 (by omega) (by omega) else (if h : i < 49694 then checkRangeFast_sound m5i_br_chk_2917 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2918 (by omega) (by omega))) else (if h : i < 49710 then checkRangeFast_sound m5i_br_chk_2919 (by omega) (by omega) else (if h : i < 49718 then checkRangeFast_sound m5i_br_chk_2920 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2921 (by omega) (by omega))))
                  else
                    (if h : i < 49750 then (if h : i < 49734 then checkRangeFast_sound m5i_br_chk_2922 (by omega) (by omega) else (if h : i < 49742 then checkRangeFast_sound m5i_br_chk_2923 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2924 (by omega) (by omega))) else (if h : i < 49758 then checkRangeFast_sound m5i_br_chk_2925 (by omega) (by omega) else (if h : i < 49766 then checkRangeFast_sound m5i_br_chk_2926 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2927 (by omega) (by omega))))
              else
                if h : i < 49870 then
                  if h : i < 49822 then
                    (if h : i < 49798 then (if h : i < 49782 then checkRangeFast_sound m5i_br_chk_2928 (by omega) (by omega) else (if h : i < 49790 then checkRangeFast_sound m5i_br_chk_2929 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2930 (by omega) (by omega))) else (if h : i < 49806 then checkRangeFast_sound m5i_br_chk_2931 (by omega) (by omega) else (if h : i < 49814 then checkRangeFast_sound m5i_br_chk_2932 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2933 (by omega) (by omega))))
                  else
                    (if h : i < 49846 then (if h : i < 49830 then checkRangeFast_sound m5i_br_chk_2934 (by omega) (by omega) else (if h : i < 49838 then checkRangeFast_sound m5i_br_chk_2935 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2936 (by omega) (by omega))) else (if h : i < 49854 then checkRangeFast_sound m5i_br_chk_2937 (by omega) (by omega) else (if h : i < 49862 then checkRangeFast_sound m5i_br_chk_2938 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2939 (by omega) (by omega))))
                else
                  if h : i < 49918 then
                    (if h : i < 49894 then (if h : i < 49878 then checkRangeFast_sound m5i_br_chk_2940 (by omega) (by omega) else (if h : i < 49886 then checkRangeFast_sound m5i_br_chk_2941 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2942 (by omega) (by omega))) else (if h : i < 49902 then checkRangeFast_sound m5i_br_chk_2943 (by omega) (by omega) else (if h : i < 49910 then checkRangeFast_sound m5i_br_chk_2944 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2945 (by omega) (by omega))))
                  else
                    (if h : i < 49942 then (if h : i < 49926 then checkRangeFast_sound m5i_br_chk_2946 (by omega) (by omega) else (if h : i < 49934 then checkRangeFast_sound m5i_br_chk_2947 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2948 (by omega) (by omega))) else (if h : i < 49950 then checkRangeFast_sound m5i_br_chk_2949 (by omega) (by omega) else (if h : i < 49958 then checkRangeFast_sound m5i_br_chk_2950 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2951 (by omega) (by omega))))
          else
            if h : i < 50350 then
              if h : i < 50158 then
                if h : i < 50062 then
                  if h : i < 50014 then
                    (if h : i < 49990 then (if h : i < 49974 then checkRangeFast_sound m5i_br_chk_2952 (by omega) (by omega) else (if h : i < 49982 then checkRangeFast_sound m5i_br_chk_2953 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2954 (by omega) (by omega))) else (if h : i < 49998 then checkRangeFast_sound m5i_br_chk_2955 (by omega) (by omega) else (if h : i < 50006 then checkRangeFast_sound m5i_br_chk_2956 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2957 (by omega) (by omega))))
                  else
                    (if h : i < 50038 then (if h : i < 50022 then checkRangeFast_sound m5i_br_chk_2958 (by omega) (by omega) else (if h : i < 50030 then checkRangeFast_sound m5i_br_chk_2959 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2960 (by omega) (by omega))) else (if h : i < 50046 then checkRangeFast_sound m5i_br_chk_2961 (by omega) (by omega) else (if h : i < 50054 then checkRangeFast_sound m5i_br_chk_2962 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2963 (by omega) (by omega))))
                else
                  if h : i < 50110 then
                    (if h : i < 50086 then (if h : i < 50070 then checkRangeFast_sound m5i_br_chk_2964 (by omega) (by omega) else (if h : i < 50078 then checkRangeFast_sound m5i_br_chk_2965 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2966 (by omega) (by omega))) else (if h : i < 50094 then checkRangeFast_sound m5i_br_chk_2967 (by omega) (by omega) else (if h : i < 50102 then checkRangeFast_sound m5i_br_chk_2968 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2969 (by omega) (by omega))))
                  else
                    (if h : i < 50134 then (if h : i < 50118 then checkRangeFast_sound m5i_br_chk_2970 (by omega) (by omega) else (if h : i < 50126 then checkRangeFast_sound m5i_br_chk_2971 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2972 (by omega) (by omega))) else (if h : i < 50142 then checkRangeFast_sound m5i_br_chk_2973 (by omega) (by omega) else (if h : i < 50150 then checkRangeFast_sound m5i_br_chk_2974 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2975 (by omega) (by omega))))
              else
                if h : i < 50254 then
                  if h : i < 50206 then
                    (if h : i < 50182 then (if h : i < 50166 then checkRangeFast_sound m5i_br_chk_2976 (by omega) (by omega) else (if h : i < 50174 then checkRangeFast_sound m5i_br_chk_2977 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2978 (by omega) (by omega))) else (if h : i < 50190 then checkRangeFast_sound m5i_br_chk_2979 (by omega) (by omega) else (if h : i < 50198 then checkRangeFast_sound m5i_br_chk_2980 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2981 (by omega) (by omega))))
                  else
                    (if h : i < 50230 then (if h : i < 50214 then checkRangeFast_sound m5i_br_chk_2982 (by omega) (by omega) else (if h : i < 50222 then checkRangeFast_sound m5i_br_chk_2983 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2984 (by omega) (by omega))) else (if h : i < 50238 then checkRangeFast_sound m5i_br_chk_2985 (by omega) (by omega) else (if h : i < 50246 then checkRangeFast_sound m5i_br_chk_2986 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2987 (by omega) (by omega))))
                else
                  if h : i < 50302 then
                    (if h : i < 50278 then (if h : i < 50262 then checkRangeFast_sound m5i_br_chk_2988 (by omega) (by omega) else (if h : i < 50270 then checkRangeFast_sound m5i_br_chk_2989 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2990 (by omega) (by omega))) else (if h : i < 50286 then checkRangeFast_sound m5i_br_chk_2991 (by omega) (by omega) else (if h : i < 50294 then checkRangeFast_sound m5i_br_chk_2992 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2993 (by omega) (by omega))))
                  else
                    (if h : i < 50326 then (if h : i < 50310 then checkRangeFast_sound m5i_br_chk_2994 (by omega) (by omega) else (if h : i < 50318 then checkRangeFast_sound m5i_br_chk_2995 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2996 (by omega) (by omega))) else (if h : i < 50334 then checkRangeFast_sound m5i_br_chk_2997 (by omega) (by omega) else (if h : i < 50342 then checkRangeFast_sound m5i_br_chk_2998 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_2999 (by omega) (by omega))))
            else
              if h : i < 50542 then
                if h : i < 50446 then
                  if h : i < 50398 then
                    (if h : i < 50374 then (if h : i < 50358 then checkRangeFast_sound m5i_br_chk_3000 (by omega) (by omega) else (if h : i < 50366 then checkRangeFast_sound m5i_br_chk_3001 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3002 (by omega) (by omega))) else (if h : i < 50382 then checkRangeFast_sound m5i_br_chk_3003 (by omega) (by omega) else (if h : i < 50390 then checkRangeFast_sound m5i_br_chk_3004 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3005 (by omega) (by omega))))
                  else
                    (if h : i < 50422 then (if h : i < 50406 then checkRangeFast_sound m5i_br_chk_3006 (by omega) (by omega) else (if h : i < 50414 then checkRangeFast_sound m5i_br_chk_3007 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3008 (by omega) (by omega))) else (if h : i < 50430 then checkRangeFast_sound m5i_br_chk_3009 (by omega) (by omega) else (if h : i < 50438 then checkRangeFast_sound m5i_br_chk_3010 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3011 (by omega) (by omega))))
                else
                  if h : i < 50494 then
                    (if h : i < 50470 then (if h : i < 50454 then checkRangeFast_sound m5i_br_chk_3012 (by omega) (by omega) else (if h : i < 50462 then checkRangeFast_sound m5i_br_chk_3013 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3014 (by omega) (by omega))) else (if h : i < 50478 then checkRangeFast_sound m5i_br_chk_3015 (by omega) (by omega) else (if h : i < 50486 then checkRangeFast_sound m5i_br_chk_3016 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3017 (by omega) (by omega))))
                  else
                    (if h : i < 50518 then (if h : i < 50502 then checkRangeFast_sound m5i_br_chk_3018 (by omega) (by omega) else (if h : i < 50510 then checkRangeFast_sound m5i_br_chk_3019 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3020 (by omega) (by omega))) else (if h : i < 50526 then checkRangeFast_sound m5i_br_chk_3021 (by omega) (by omega) else (if h : i < 50534 then checkRangeFast_sound m5i_br_chk_3022 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3023 (by omega) (by omega))))
              else
                if h : i < 50638 then
                  if h : i < 50590 then
                    (if h : i < 50566 then (if h : i < 50550 then checkRangeFast_sound m5i_br_chk_3024 (by omega) (by omega) else (if h : i < 50558 then checkRangeFast_sound m5i_br_chk_3025 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3026 (by omega) (by omega))) else (if h : i < 50574 then checkRangeFast_sound m5i_br_chk_3027 (by omega) (by omega) else (if h : i < 50582 then checkRangeFast_sound m5i_br_chk_3028 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3029 (by omega) (by omega))))
                  else
                    (if h : i < 50614 then (if h : i < 50598 then checkRangeFast_sound m5i_br_chk_3030 (by omega) (by omega) else (if h : i < 50606 then checkRangeFast_sound m5i_br_chk_3031 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3032 (by omega) (by omega))) else (if h : i < 50622 then checkRangeFast_sound m5i_br_chk_3033 (by omega) (by omega) else (if h : i < 50630 then checkRangeFast_sound m5i_br_chk_3034 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3035 (by omega) (by omega))))
                else
                  if h : i < 50686 then
                    (if h : i < 50662 then (if h : i < 50646 then checkRangeFast_sound m5i_br_chk_3036 (by omega) (by omega) else (if h : i < 50654 then checkRangeFast_sound m5i_br_chk_3037 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3038 (by omega) (by omega))) else (if h : i < 50670 then checkRangeFast_sound m5i_br_chk_3039 (by omega) (by omega) else (if h : i < 50678 then checkRangeFast_sound m5i_br_chk_3040 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3041 (by omega) (by omega))))
                  else
                    (if h : i < 50710 then (if h : i < 50694 then checkRangeFast_sound m5i_br_chk_3042 (by omega) (by omega) else (if h : i < 50702 then checkRangeFast_sound m5i_br_chk_3043 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3044 (by omega) (by omega))) else (if h : i < 50718 then checkRangeFast_sound m5i_br_chk_3045 (by omega) (by omega) else (if h : i < 50726 then checkRangeFast_sound m5i_br_chk_3046 (by omega) (by omega) else checkRangeFast_sound m5i_br_chk_3047 (by omega) (by omega))))

private theorem m5i_br_all : ∀ i < 50727, (m5i_checkBrAt) i = true := fun i hi =>
  if h1 : i < 29077 then
    if h2 : i < 14691 then m5i_br_all_0 i h2 else m5i_br_all_1 i (by omega) h1
  else
    if h2 : i < 42302 then m5i_br_all_2 i (by omega) h2 else m5i_br_all_3 i (by omega) hi

private theorem m5i_init_all : ∀ i < 111, (m5i_checkInitOne) i = true := fun i hi =>
  if h : i < 54 then
    if h : i < 24 then
      (if h : i < 12 then (if h : i < 6 then checkRangeFast_sound m5i_init_chk_0 (by omega) (by omega) else checkRangeFast_sound m5i_init_chk_1 (by omega) (by omega)) else (if h : i < 18 then checkRangeFast_sound m5i_init_chk_2 (by omega) (by omega) else checkRangeFast_sound m5i_init_chk_3 (by omega) (by omega)))
    else
      (if h : i < 36 then (if h : i < 30 then checkRangeFast_sound m5i_init_chk_4 (by omega) (by omega) else checkRangeFast_sound m5i_init_chk_5 (by omega) (by omega)) else (if h : i < 42 then checkRangeFast_sound m5i_init_chk_6 (by omega) (by omega) else (if h : i < 48 then checkRangeFast_sound m5i_init_chk_7 (by omega) (by omega) else checkRangeFast_sound m5i_init_chk_8 (by omega) (by omega))))
  else
    if h : i < 84 then
      (if h : i < 66 then (if h : i < 60 then checkRangeFast_sound m5i_init_chk_9 (by omega) (by omega) else checkRangeFast_sound m5i_init_chk_10 (by omega) (by omega)) else (if h : i < 72 then checkRangeFast_sound m5i_init_chk_11 (by omega) (by omega) else (if h : i < 78 then checkRangeFast_sound m5i_init_chk_12 (by omega) (by omega) else checkRangeFast_sound m5i_init_chk_13 (by omega) (by omega))))
    else
      (if h : i < 96 then (if h : i < 90 then checkRangeFast_sound m5i_init_chk_14 (by omega) (by omega) else checkRangeFast_sound m5i_init_chk_15 (by omega) (by omega)) else (if h : i < 101 then checkRangeFast_sound m5i_init_chk_16 (by omega) (by omega) else (if h : i < 106 then checkRangeFast_sound m5i_init_chk_17 (by omega) (by omega) else checkRangeFast_sound m5i_init_chk_18 (by omega) (by omega))))

theorem m5i_closedOK (iid : Nat) : (m5i_table iid).closedOK = true := by
  unfold m5i_table m5i_nodePool
  apply mkFixTableV2_closedOK m5i_vecs0 m5i_pools0 m5i_stbl_all m5i_vst_all m5i_pe_all
  intro g1 hg1
  have hc : m5i_clusterOf iid < m5i_K := Nat.mod_lt _ (by decide)
  have hidx : m5i_clusterOf iid * m5i_NG + g1 < m5i_K * m5i_NG := by
    have h1 : (m5i_clusterOf iid + 1) * m5i_NG ≤ m5i_K * m5i_NG := Nat.mul_le_mul_right m5i_NG hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hn := m5i_node_all (m5i_clusterOf iid * m5i_NG + g1) hidx
  unfold m5i_checkNodeAll at hn
  have hdiv : (m5i_clusterOf iid * m5i_NG + g1) / m5i_NG = m5i_clusterOf iid := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < m5i_NG), Nat.div_eq_of_lt hg1, Nat.add_zero]
  have hmod : (m5i_clusterOf iid * m5i_NG + g1) % m5i_NG = g1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg1]
  simpa only [hdiv, hmod] using hn

private lemma m5i_rawCode_inj {p1 p2 l1 l2 r1 r2 : Nat} {f1 f2 : Bool} {s1 s2 : FrozenState}
    (hl1 : l1 ≤ 23) (hl2 : l2 ≤ 23) (hr1 : r1 ≤ 23) (hr2 : r2 ≤ 23)
    (h31 : s1.prevPrev ≠ .st3 ∧ s1.prev ≠ .st3) (h32 : s2.prevPrev ≠ .st3 ∧ s2.prev ≠ .st3)
    (hz1 : s1.rClosed = 0 ∧ s1.rTele = 0 ∧ s1.has60 = false ∧ s1.age = 0 ∧ s1.atR.val = 0)
    (hz2 : s2.rClosed = 0 ∧ s2.rTele = 0 ∧ s2.has60 = false ∧ s2.age = 0 ∧ s2.atR.val = 0)
    (heq : m5i_rawCode p1 f1 l1 r1 s1 = m5i_rawCode p2 f2 l2 r2 s2) :
    p1 = p2 ∧ f1 = f2 ∧ l1 = l2 ∧ r1 = r2 ∧ s1 = s2 := by
  unfold m5i_rawCode at heq
  have h1 := colIdx6_lt5 h31.1; have h2 := colIdx6_lt5 h32.1
  have h3 := colIdx6_lt5 h31.2; have h4 := colIdx6_lt5 h32.2
  have hox1 := s1.inOneX.isLt; have hox2 := s2.inOneX.isLt
  set bf1 : Nat := if f1 then 1 else 0; have hbf1 : bf1 < 2 := by dsimp [bf1]; cases f1 <;> decide
  set bf2 : Nat := if f2 then 1 else 0; have hbf2 : bf2 < 2 := by dsimp [bf2]; cases f2 <;> decide
  set bm1 : Nat := if s1.merged then 1 else 0; have hbm1 : bm1 < 2 := by dsimp [bm1]; cases s1.merged <;> decide
  set bm2 : Nat := if s2.merged then 1 else 0; have hbm2 : bm2 < 2 := by dsimp [bm2]; cases s2.merged <;> decide
  set br1 : Nat := if s1.reqNext then 1 else 0; have hbr1 : br1 < 2 := by dsimp [br1]; cases s1.reqNext <;> decide
  set br2 : Nat := if s2.reqNext then 1 else 0; have hbr2 : br2 < 2 := by dsimp [br2]; cases s2.reqNext <;> decide
  set bl1 : Nat := if s1.leftBusy then 1 else 0; have hbl1 : bl1 < 2 := by dsimp [bl1]; cases s1.leftBusy <;> decide
  set bl2 : Nat := if s2.leftBusy then 1 else 0; have hbl2 : bl2 < 2 := by dsimp [bl2]; cases s2.leftBusy <;> decide
  have hp : p1 = p2 := by omega
  have hf : bf1 = bf2 := by omega
  have hl : l1 = l2 := by omega
  have hr : r1 = r2 := by omega
  have hpp := colIdx6_inj (show colIdx6 s1.prevPrev = colIdx6 s2.prevPrev by omega)
  have hpv := colIdx6_inj (show colIdx6 s1.prev = colIdx6 s2.prev by omega)
  have hbm : bm1 = bm2 := by omega
  have hbr : br1 = br2 := by omega
  have hbl : bl1 = bl2 := by omega
  have hox : s1.inOneX = s2.inOneX := Fin.ext (by omega)
  have hf' : f1 = f2 := by revert hf; dsimp only [bf1, bf2]; cases f1 <;> cases f2 <;> decide
  have hm : s1.merged = s2.merged := by revert hbm; dsimp only [bm1, bm2]; cases s1.merged <;> cases s2.merged <;> decide
  have hrn : s1.reqNext = s2.reqNext := by revert hbr; dsimp only [br1, br2]; cases s1.reqNext <;> cases s2.reqNext <;> decide
  have hlb : s1.leftBusy = s2.leftBusy := by revert hbl; dsimp only [bl1, bl2]; cases s1.leftBusy <;> cases s2.leftBusy <;> decide
  have hrc : s1.rClosed = s2.rClosed := by omega
  have hrt : s1.rTele = s2.rTele := by omega
  have hh6 : s1.has60 = s2.has60 := by rw [hz1.2.2.1, hz2.2.2.1]
  have hag : s1.age = s2.age := by omega
  have har : s1.atR = s2.atR := Fin.ext (by omega)
  rcases s1 with ⟨a1,b1,c1,d1,e1,f1',g1,h1',i1',j1,k1⟩
  rcases s2 with ⟨a2,b2,c2,d2,e2,f2',g2,h2',i2',j2,k2⟩
  dsimp only at hpp hpv hm hrn hrc hrt hh6 hlb hox hag har
  subst hp hf' hl hr hpp hpv hm hrn hrc hrt hh6 hlb hox hag har
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma m5iL_decode {l4 : Nat} {s : FrozenState}
    (hlt : m5iL_gidOf l4 s < m5iL_NG) (hl4 : l4 ≤ 23)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) :
    let g := m5iL_gidOf l4 s
    m5i_gPh.get g = 0 ∧ m5i_gL4.get g = l4 ∧ m5i_gFS.get g = s := by
  unfold m5iL_gidOf at hlt
  by_cases h3 : (s.prevPrev == .st3 || s.prev == .st3) = true
  · simp [h3] at hlt; exact absurd hlt (by decide)
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hlt
    have h3s : s.prevPrev ≠ .st3 ∧ s.prev ≠ .st3 := ⟨fun h => h3 (by simp [h]), fun h => h3 (by simp [h])⟩
    set g := bsearchT16_24 m5i_gCode m5i_NG (m5i_rawCode 0 false l4 0 s)
    have hg_eq : m5iL_gidOf l4 s = g := by unfold m5iL_gidOf; simp [h3, g]
    have hglt : g < m5i_NG := lt_trans hlt (by decide : m5iL_NG < m5i_NG)
    dsimp only; rw [hg_eq]
    have hinv := bsearchT16_24_sound hglt
    have hm := m5i_meta_all g hglt; unfold m5i_checkMetaOne at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hm
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hl4'⟩, hr4'⟩, hpp'⟩, hp'⟩, hrc'⟩, hrt'⟩, hh6'⟩, hag'⟩, har'⟩, _⟩, hceq'⟩ := hm.1
    have hcd := hceq'.trans hinv
    obtain ⟨hp, _, hl, _, hs⟩ := m5i_rawCode_inj hl4' hl4 hr4' (by omega) ⟨hpp', hp'⟩ h3s ⟨hrc', hrt', hh6', hag', har'⟩ hz hcd
    exact ⟨hp, hl, hs⟩

private lemma m5iR_decode {lf : Bool} {l4 r4 : Nat} {s : FrozenState}
    (hlt : m5iR_gidOf lf l4 r4 s < m5i_NG) (hl4 : l4 ≤ 23) (hr4 : r4 ≤ 23)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) :
    let g := m5iR_gidOf lf l4 r4 s
    m5i_gPh.get g = 1 ∧ m5i_gLf.get g = lf ∧ m5i_gL4.get g = l4 ∧ m5i_gR4.get g = r4 ∧ m5i_gFS.get g = stripLB s := by
  unfold m5iR_gidOf at hlt
  by_cases h3 : (s.prevPrev == .st3 || s.prev == .st3) = true
  · simp [h3] at hlt
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hlt
    have h3s : (stripLB s).prevPrev ≠ .st3 ∧ (stripLB s).prev ≠ .st3 := ⟨fun h => h3 (by simp [stripLB] at h; simp [h]), fun h => h3 (by simp [stripLB] at h; simp [h])⟩
    set g := bsearchT16_24 m5i_gCode m5i_NG (m5i_rawCode 1 lf l4 r4 (stripLB s))
    have hg_eq : m5iR_gidOf lf l4 r4 s = g := by unfold m5iR_gidOf; simp [h3, g]
    dsimp only; rw [hg_eq]
    have hinv := bsearchT16_24_sound hlt
    have hm := m5i_meta_all g hlt; unfold m5i_checkMetaOne at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hm
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hl4'⟩, hr4'⟩, hpp'⟩, hp'⟩, hrc'⟩, hrt'⟩, hh6'⟩, hag'⟩, har'⟩, _⟩, hceq'⟩ := hm.1
    have hcd := hceq'.trans hinv
    have hzs : (stripLB s).rClosed = 0 ∧ (stripLB s).rTele = 0 ∧ (stripLB s).has60 = false ∧ (stripLB s).age = 0 ∧ (stripLB s).atR.val = 0 := by
      simp [stripLB, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
    exact m5i_rawCode_inj hl4' hl4 hr4' hr4 ⟨hpp', hp'⟩ h3s ⟨hrc', hrt', hh6', hag', har'⟩ hzs hcd

theorem m5iL_step_mem {iid l4 : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hlt : m5iL_gidOf l4 s < m5iL_NG) (hl4 : l4 < 23) (hc : c ≠ .st3)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0)
    (htr : (b, s') ∈ frozenTransitions 0 s (l4 + 1) c) :
    m5iL_gidOf (l4 + 1) s' < m5iL_NG ∧
    (s'.rClosed = 0 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ s'.age = 0 ∧ s'.atR.val = 0) ∧
    (m5iL_gidOf l4 s, m5iL_gidOf (l4 + 1) s', b.params s c) ∈ (m5i_table iid).edges := by
  obtain ⟨hph, hl_eq, hs_eq⟩ := m5iL_decode hlt (by omega) hz
  set g := m5iL_gidOf l4 s
  have hglt : g < m5i_NG := lt_trans hlt (by decide : m5iL_NG < m5i_NG)
  have hm := m5i_meta_all g hglt; unfold m5i_checkMetaOne at hm
  simp only [Bool.and_eq_true] at hm
  have hsteps := hm.2; rw [hph, hl_eq, hs_eq] at hsteps
  simp only [beq_self_eq_true, ↓reduceIte, hl4] at hsteps
  have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
  have h2 := List.all_eq_true.mp h1 (b, s') htr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨h2.1, frozenTransitions0_inv hz htr, ?_⟩
  obtain ⟨er, her_mem, her_ok⟩ := List.any_eq_true.mp h2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at her_ok
  have her_eq : er = (m5iL_gidOf (l4 + 1) s', er.2) := Prod.ext her_ok.1 rfl
  rw [← her_ok.2]; exact mkFixTableV2_mem_edges hglt (her_eq ▸ her_mem)

theorem m5iR_step_mem {iid : Nat} {lf : Bool} {l4 r4 : Nat} {s s' : FrozenState}
    {c : V10ColState} {b : FrozenBranch}
    (hlt : m5iR_gidOf lf l4 r4 s < m5i_NG) (hl4 : l4 ≤ 23) (hr4 : r4 < m5i_maxR l4 lf)
    (hc : c ≠ .st3)
    (hz : s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0)
    (htr : (b, s') ∈ frozenTransitions 0 s (r4 + 1) c) :
    m5iR_gidOf lf l4 (r4 + 1) s' < m5i_NG ∧
    (s'.rClosed = 0 ∧ s'.rTele = 0 ∧ s'.has60 = false ∧ s'.age = 0 ∧ s'.atR.val = 0) ∧
    (m5iR_gidOf lf l4 r4 s, m5iR_gidOf lf l4 (r4 + 1) s', b.params s c) ∈ (m5i_table iid).edges := by
  have hr23 : r4 ≤ 23 := by
    have hmr : m5i_maxR l4 lf ≤ 23 := by
      unfold m5i_maxR m5i_maxRList; clear hlt hr4
      cases lf <;> match l4 with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide | _ + 24 => omega
    omega
  obtain ⟨hph, hlf_eq, hl_eq, hr_eq, hs_eq⟩ := m5iR_decode hlt hl4 hr23 hz
  set g := m5iR_gidOf lf l4 r4 s
  have hm := m5i_meta_all g hlt; unfold m5i_checkMetaOne at hm
  simp only [Bool.and_eq_true] at hm
  have hsteps := hm.2; rw [hph, hlf_eq, hl_eq, hr_eq, hs_eq] at hsteps
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hr4] at hsteps
  obtain ⟨b', s'', htr_sl, hpar_eq, _, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
  have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
  have h2 := List.all_eq_true.mp h1 (b', s'') htr_sl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  have hgid_eq : m5iR_gidOf lf l4 (r4 + 1) s' = m5iR_gidOf lf l4 (r4 + 1) s'' := by
    unfold m5iR_gidOf
    have hpp_e : s''.prevPrev = s'.prevPrev := by simpa [stripLB] using congrArg FrozenState.prevPrev hsl_eq
    have hp_e : s''.prev = s'.prev := by simpa [stripLB] using congrArg FrozenState.prev hsl_eq
    rw [hpp_e, hp_e, hsl_eq]
  refine ⟨hgid_eq ▸ h2.1, frozenTransitions0_inv hz htr, ?_⟩
  obtain ⟨er, her_mem, her_ok⟩ := List.any_eq_true.mp h2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at her_ok
  have her_eq : er = (m5iR_gidOf lf l4 (r4 + 1) s', er.2) := Prod.ext (her_ok.1.trans hgid_eq.symm) rfl
  have hp_eq : m5i_rcps.get er.2 = b.params s c := her_ok.2.trans hpar_eq
  rw [← hp_eq]; exact mkFixTableV2_mem_edges hlt (her_eq ▸ her_mem)

theorem m5iL_init_std {iid : Nat} (hi : iid < m5i_Ninp)
    {P13 : List DP13} {tL_in : Bool} (hpin : poolGet (m5i_inpPin.get iid) = (.std P13, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let g0 := m5iL_gidOf 1 (frozenInit c1)
    g0 < m5iL_NG ∧
    poolLeBool DP10.leBool ((m5i_table iid).poolAt g0)
      (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt
        (poolPrepNonM1 tL_in true (m5i_inpFirst.get iid) (m5i_inpEm.get iid) P13)) = true := by
  have hc := m5i_init_all iid hi; unfold m5i_checkInitOne at hc
  have hmem : c1 ∈ ([V10ColState.st2, .st1R, .st1X, .st0] : List V10ColState) := by clear * - h1 h3; cases c1 <;> simp_all
  have h1' := List.all_eq_true.mp hc c1 hmem
  rw [Bool.and_eq_true, decide_eq_true_eq] at h1'
  refine ⟨h1'.1, ?_⟩; rw [m5i_table, mkFixTableV2_poolAt (lt_trans h1'.1 (by decide : m5iL_NG < m5i_NG))]
  by_cases h0 : m5i_nodePool iid (m5iL_gidOf 1 (frozenInit c1)) = 0
  · rw [h0, m5i_pools0]; exact poolLeBool_sink_poolI m5i_vecs0 _
  · have h2 := h1'.2; simp only [beq_iff_eq, h0, ↓reduceIte, hpin] at h2
    have hch0 : ∀ d : DP13, (if tL_in = true then d.chargeXp 0 else d) = d := fun d => by cases tL_in <;> rfl
    simp only [hch0] at h2
    have hlift : ∀ f : DP13 → DP10,
        P13.all (fun d => (m5i_pools.get (m5i_nodePool iid (m5iL_gidOf 1 (frozenInit c1)))).any (fun vid => DP10.leBool (decodeVecI m5i_stMap (m5i_vecs.get vid)) (f d))) = true →
        P13.all (fun d => (decodePoolI m5i_stMap m5i_vecs (m5i_pools.get (m5i_nodePool iid (m5iL_gidOf 1 (frozenInit c1))))).any (fun w => DP10.leBool w (f d))) = true := by
      intro f hf; rw [List.all_eq_true]; intro d hd
      obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hf d hd)
      rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI m5i_stMap (m5i_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, hle⟩
    unfold poolPrepNonM1
    simp only [Bool.not_true, Bool.and_false]
    cases hcl : (!m5i_inpFirst.get iid && m5i_inpEm.get iid != 1)
    · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier; apply poolLeBool_paretoMap_fast_dp10; exact hlift _ h2
    · simp only [hcl, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier poolCloseS13; apply poolLeBool_paretoMap2_fast; exact hlift _ h2

theorem m5iL_init_m1 {iid : Nat} (hi : iid < m5i_Ninp)
    {P14 : List DP14} {tL_in : Bool} (hpin : poolGet (m5i_inpPin.get iid) = (.m1 P14, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let g0 := m5iL_gidOf 1 (frozenInit c1)
    g0 < m5iL_NG ∧
    poolLeBool DP10.leBool ((m5i_table iid).poolAt g0)
      (poolInitRunFromM1 (m5i_inpEm.get iid == 2) c1.hasL (decide (c1 = .st2)) c1.qExt
        (if c1 = .st2 then 1 else 2) P14) = true := by
  have hc := m5i_init_all iid hi; unfold m5i_checkInitOne at hc
  have hmem : c1 ∈ ([V10ColState.st2, .st1R, .st1X, .st0] : List V10ColState) := by clear * - h1 h3; cases c1 <;> simp_all
  have h1' := List.all_eq_true.mp hc c1 hmem
  rw [Bool.and_eq_true, decide_eq_true_eq] at h1'
  refine ⟨h1'.1, ?_⟩; rw [m5i_table, mkFixTableV2_poolAt (lt_trans h1'.1 (by decide : m5iL_NG < m5i_NG))]
  by_cases h0 : m5i_nodePool iid (m5iL_gidOf 1 (frozenInit c1)) = 0
  · rw [h0, m5i_pools0]; exact poolLeBool_sink_poolI m5i_vecs0 _
  · have h2 := h1'.2; simp only [beq_iff_eq, h0, ↓reduceIte, hpin] at h2
    have his2 : (c1 == V10ColState.st2) = decide (c1 = .st2) := by cases c1 <;> rfl
    rw [his2] at h2; unfold poolInitRunFromM1; apply poolLeBool_paretoMap_fast_dp10
    rw [List.all_eq_true]; intro d hd
    obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 d hd)
    rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI m5i_stMap (m5i_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, hle⟩

private lemma m5i_checkExtO6At_sound {j p1 oid : Nat} {l4g2 : Bool} {s : FrozenState}
    (hj : j < m5i_Neo6) (hp1 : p1 < m5i_Mp) (hoid : oid < m5i_Mo6)
    (hkey : m5i_extO6Key.get j = m5i_packExtO6 (m5i_specO6Id l4g2 s) p1 oid) :
    poolLeBool DP6.leBool (decodePoolI6 (m5i_o6PoolsI.get oid))
      (poolExtractRunToOpen6 l4g2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
        (decodePoolI m5i_stMap m5i_vecs (m5i_pools.get p1))) = true := by
  have h := m5i_eo6_all j hj; unfold m5i_checkExtO6At at h; rw [hkey] at h; unfold m5i_packExtO6 at h
  have hm1 : ((m5i_specO6Id l4g2 s * m5i_Mp + p1) * m5i_Mo6 + oid) % m5i_Mo6 = oid := by rw [Nat.mul_comm _ m5i_Mo6, Nat.mul_add_mod, Nat.mod_eq_of_lt hoid]
  have hd1 : ((m5i_specO6Id l4g2 s * m5i_Mp + p1) * m5i_Mo6 + oid) / m5i_Mo6 = m5i_specO6Id l4g2 s * m5i_Mp + p1 := by rw [Nat.mul_comm _ m5i_Mo6, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoid, Nat.add_zero]
  have hm2 : (m5i_specO6Id l4g2 s * m5i_Mp + p1) % m5i_Mp = p1 := by rw [Nat.mul_comm _ m5i_Mp, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1]
  have hd2 : (m5i_specO6Id l4g2 s * m5i_Mp + p1) / m5i_Mp = m5i_specO6Id l4g2 s := by rw [Nat.mul_comm _ m5i_Mp, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hp1, Nat.add_zero]
  simp only [hm1, hd1, hm2, hd2] at h
  set sp := m5i_specO6Id l4g2 s
  have hsp_all : ∀ b0 b1 b2 b3 b4 : Bool,
      let sp' := ((((if b0 then 1 else 0) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)) * 2 + (if b4 then 1 else 0)
      sp' < 32 ∧ ((sp' % 2) == 1) = b4 ∧ (((sp' / 2) % 2) == 1) = b3 ∧ ((((sp' / 2) / 2) % 2) == 1) = b2 ∧
      (((((sp' / 2) / 2) / 2) % 2) == 1) = b1 ∧ ((((sp' / 2) / 2) / 2) / 2 == 1) = b0 := by
    intro b0 b1 b2 b3 b4; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  obtain ⟨hsp_lt, h4, h3, h2, h1, h0⟩ := hsp_all l4g2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
  have hrow := m5i_eo6tbl_all sp hsp_lt; unfold m5i_checkExtO6TblRow at hrow; dsimp only at hrow
  have h4' : ((sp % 2) == 1) = s.merged := h4
  have h3' : (((sp / 2) % 2) == 1) = s.prev.hasL := h3
  have h2' : ((((sp / 2) / 2) % 2) == 1) = s.prev.hasR := h2
  have h1' : (((((sp / 2) / 2) / 2) % 2) == 1) = s.prevPrev.hasR := h1
  have h0' : ((((sp / 2) / 2) / 2) / 2 == 1) = l4g2 := h0
  rw [h4', h3', h2', h1', h0'] at hrow
  exact checkPoolExtO6V2_sound hrow h

private lemma m5i_checkBrAt_sound {j extU5 qR1 oid pdst : Nat} {has_sL has_rR adjL adjR sAdj rAdj : Bool}
    (hj : j < m5i_Nbr) (hext : extU5 < 5) (hq : qR1 < 2) (hoid : oid < m5i_Mo6) (hpdst : pdst < m5i_Mp)
    (hkey : m5i_brKey.get j = m5i_packBr has_sL has_rR adjL adjR sAdj rAdj extU5 qR1 oid pdst) :
    poolLeBool DP10.leBool (decodePoolI m5i_stMap m5i_vecs (m5i_pools.get pdst))
      (poolBridgeMid5ToRun has_sL has_rR adjL adjR sAdj rAdj extU5 qR1 (decodePoolI6 (m5i_o6PoolsI.get oid))) = true := by
  have h := m5i_br_all j hj; unfold m5i_checkBrAt at h; rw [hkey] at h; unfold m5i_packBr at h
  set head := m5i_packBrHead has_sL has_rR adjL adjR sAdj rAdj extU5 qR1
  have hm1 : ((head * m5i_Mo6 + oid) * m5i_Mp + pdst) % m5i_Mp = pdst := by rw [Nat.mul_comm _ m5i_Mp, Nat.mul_add_mod, Nat.mod_eq_of_lt hpdst]
  have hd1 : ((head * m5i_Mo6 + oid) * m5i_Mp + pdst) / m5i_Mp = head * m5i_Mo6 + oid := by rw [Nat.mul_comm _ m5i_Mp, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hpdst, Nat.add_zero]
  have hm2 : (head * m5i_Mo6 + oid) % m5i_Mo6 = oid := by rw [Nat.mul_comm _ m5i_Mo6, Nat.mul_add_mod, Nat.mod_eq_of_lt hoid]
  have hd2 : (head * m5i_Mo6 + oid) / m5i_Mo6 = head := by rw [Nat.mul_comm _ m5i_Mo6, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hoid, Nat.add_zero]
  simp only [hm1, hd1, hm2, hd2] at h
  have hbit : ∀ (x : Nat) (b : Bool), ((x * 2 + (if b then 1 else 0)) % 2 == 1) = b := fun x b => by
    cases b
    · change ((x * 2 + 0) % 2 == 1) = false; rw [show (x * 2 + 0) % 2 = 0 by omega]; rfl
    · change ((x * 2 + 1) % 2 == 1) = true; rw [show (x * 2 + 1) % 2 = 1 by omega]; rfl
  have htop : ∀ b : Bool, ((if b then 1 else 0) == 1) = b := fun b => by cases b <;> rfl
  set b0 : Nat := if has_sL then 1 else 0; have hb0 : b0 < 2 := by dsimp [b0]; cases has_sL <;> decide
  set b1 : Nat := if has_rR then 1 else 0; have hb1 : b1 < 2 := by dsimp [b1]; cases has_rR <;> decide
  set b2 : Nat := if adjL then 1 else 0; have hb2 : b2 < 2 := by dsimp [b2]; cases adjL <;> decide
  set b3 : Nat := if adjR then 1 else 0; have hb3 : b3 < 2 := by dsimp [b3]; cases adjR <;> decide
  set b4 : Nat := if sAdj then 1 else 0; have hb4 : b4 < 2 := by dsimp [b4]; cases sAdj <;> decide
  set b5 : Nat := if rAdj then 1 else 0; have hb5 : b5 < 2 := by dsimp [b5]; cases rAdj <;> decide
  have hdef : head = (((((((b0 * 2 + b1) * 2 + b2) * 2 + b3) * 2 + b4) * 2 + b5) * 5 + extU5) * 2 + qR1) := rfl
  have hh_lt : head < 640 := by omega
  have hrow := m5i_brtbl_all head hh_lt; unfold m5i_checkBrTblRow at hrow; dsimp only at hrow
  have hd_q : head % 2 = qR1 := by omega
  have hd_e : (head / 2) % 5 = extU5 := by omega
  have hd_rA : (((head / 2) / 5) % 2 == 1) = rAdj := by
    rw [show (head / 2) / 5 = ((((b0 * 2 + b1) * 2 + b2) * 2 + b3) * 2 + b4) * 2 + b5 by omega]; exact hbit _ rAdj
  have hd_sA : ((((head / 2) / 5) / 2) % 2 == 1) = sAdj := by
    rw [show ((head / 2) / 5) / 2 = (((b0 * 2 + b1) * 2 + b2) * 2 + b3) * 2 + b4 by omega]; exact hbit _ sAdj
  have hd_aR : (((((head / 2) / 5) / 2) / 2) % 2 == 1) = adjR := by
    rw [show (((head / 2) / 5) / 2) / 2 = ((b0 * 2 + b1) * 2 + b2) * 2 + b3 by omega]; exact hbit _ adjR
  have hd_aL : ((((((head / 2) / 5) / 2) / 2) / 2) % 2 == 1) = adjL := by
    rw [show ((((head / 2) / 5) / 2) / 2) / 2 = (b0 * 2 + b1) * 2 + b2 by omega]; exact hbit _ adjL
  have hd_rR : (((((((head / 2) / 5) / 2) / 2) / 2) / 2) % 2 == 1) = has_rR := by
    rw [show (((((head / 2) / 5) / 2) / 2) / 2) / 2 = b0 * 2 + b1 by omega]; exact hbit _ has_rR
  have hd_sL : (((((((head / 2) / 5) / 2) / 2) / 2) / 2) / 2 == 1) = has_sL := by
    rw [show ((((((head / 2) / 5) / 2) / 2) / 2) / 2) / 2 = b0 by omega]; exact htop has_sL
  rw [hd_q, hd_e, hd_rA, hd_sA, hd_aR, hd_aL, hd_rR, hd_sL] at hrow
  exact checkPoolBrMid5V2_sound hrow h

private lemma m5i_extByVExt_sound {kind p1 pout : Nat} {m2 : Bool} {s : FrozenState}
    (hk : kind ≤ 2) (hpout : pout < m5i_NoutMax)
    (hcov : checkPoolExtByVExt m5i_Mv m5i_pools m5i_vExt (m5i_specExtId kind m2 s) p1 pout = true) :
    (kind = 0 → poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0
        (decodePoolI m5i_stMap m5i_vecs (m5i_pools.get p1))) = true) ∧
    (kind = 1 → poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false true 0
        (decodePoolI m5i_stMap m5i_vecs (m5i_pools.get p1))) = true) ∧
    (kind = 2 → poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToM1In m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false
        (decodePoolI m5i_stMap m5i_vecs (m5i_pools.get p1))) = true) := by
  have hpout_ok := m5i_outPool_all pout hpout; unfold m5i_checkOutPoolOne at hpout_ok
  set sp := m5i_specExtId kind m2 s
  have hsp_all : ∀ k ≤ 2, ∀ b0 b1 b2 b3 b4 : Bool,
      let sp' := ((((k * 2 + (if b0 then 1 else 0)) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)) * 2 + (if b4 then 1 else 0)
      sp' < 96 ∧ ((sp' % 2) == 1) = b4 ∧ (((sp' / 2) % 2) == 1) = b3 ∧ ((((sp' / 2) / 2) % 2) == 1) = b2 ∧
      (((((sp' / 2) / 2) / 2) % 2) == 1) = b1 ∧ ((((((sp' / 2) / 2) / 2) / 2) % 2) == 1) = b0 ∧
      ((((((sp' / 2) / 2) / 2) / 2) / 2)) = k := by
    intro k hk' b0 b1 b2 b3 b4
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  obtain ⟨hsp_lt, h4, h3, h2, h1, h0, hkd⟩ := hsp_all kind hk m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
  have hrow := m5i_exttbl_all sp hsp_lt; unfold m5i_checkExtTblRow at hrow; dsimp only at hrow
  have h4' : ((sp % 2) == 1) = s.merged := h4
  have h3' : (((sp / 2) % 2) == 1) = s.prev.hasL := h3
  have h2' : ((((sp / 2) / 2) % 2) == 1) = s.prev.hasR := h2
  have h1' : (((((sp / 2) / 2) / 2) % 2) == 1) = s.prevPrev.hasR := h1
  have h0' : ((((((sp / 2) / 2) / 2) / 2) % 2) == 1) = m2 := h0
  have hkd' : ((((((sp / 2) / 2) / 2) / 2) / 2)) = kind := hkd
  rw [h4', h3', h2', h1', h0', hkd'] at hrow
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hrow; exact poolExtFrontierByVExt_sound hpout_ok m5i_vext_all hcov hrow
  · subst h1; simp only [Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrow; exact poolExtFrontierByVExt_sound hpout_ok m5i_vext_all hcov hrow
  · subst h2; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hrow; exact poolExtM1InByVExt_sound hpout_ok m5i_vext_all hcov hrow

private lemma v10Lookup_pair_bounds {tbl : List (Nat × List (Nat × Nat))} {a b cid lo hi : Nat}
    (hall : tbl.all (fun e => e.2.all fun p => decide (lo ≤ p.1) && decide (p.1 ≤ hi) && decide (lo ≤ p.2) && decide (p.2 ≤ hi)) = true)
    (h : v10Lookup tbl (a, b) = some cid) : lo ≤ a ∧ a ≤ hi ∧ lo ≤ b ∧ b ≤ hi :=
  (v10Lookup_spec h (P := fun _ => True) (Q := fun _ p => lo ≤ p.1 ∧ p.1 ≤ hi ∧ lo ≤ p.2 ∧ p.2 ≤ hi) (fun e he =>
    ⟨trivial, fun y hy => by
      have := List.all_eq_true.mp (List.all_eq_true.mp hall e he) y hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩⟩)).2

private lemma m5iCanon_bounds {lf rf : Bool} {l4 r4 cid : Nat}
    (h : m5iCanon lf rf l4 r4 = some cid) : 1 ≤ l4 ∧ l4 ≤ 23 ∧ 1 ≤ r4 ∧ r4 ≤ 23 := by
  unfold m5iCanon at h
  cases lf <;> cases rf <;> exact v10Lookup_pair_bounds (by decide) h

theorem m5i_edge_sound {eid : Nat} (heid : eid < 4534)
    {pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hcid : m5i_isCid cid = true) :
    let iid := m5i_edgeIid.get eid
    iid < m5i_Ninp ∧ m5i_inpPin.get iid = pid_in ∧ m5i_inpEm.get iid = em_in ∧
    m5i_inpFirst.get iid = is_first ∧
    ∃ A : List DP13, poolGet pid_out = (.std A, true) ∧
      ∀ lf rf l4 r4, m5iCanon lf rf l4 r4 = some cid →
        1 ≤ l4 ∧ l4 ≤ 23 ∧ 1 ≤ r4 ∧ r4 ≤ 23 ∧ r4 ≤ m5i_maxR l4 lf ∧
        (∀ s : FrozenState,
          (s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) →
          m5iL_gidOf l4 s < m5iL_NG → lf = !s.leftBusy →
          poolLeBool DP6.leBool (m5i_open6 iid l4 lf s.prev.hasR)
            (poolExtractRunToOpen6 (decide (2 ≤ l4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
              ((m5i_table iid).poolAt (m5iL_gidOf l4 s))) = true) ∧
        (∀ has_sL adjL adjR sAdj rAdj deg6 : Bool, ∀ c1 : V10ColState, c1 ≠ .st3 →
          (sAdj = true → has_sL = true) → (rAdj = true → c1.hasL = true) →
          (deg6 = true → has_sL = true ∧ c1.hasL = true ∧ adjL = true ∧ adjR = true ∧ sAdj = true ∧ rAdj = true) →
          m5i_open6 iid l4 lf has_sL ≠ [] →
          let extU5 := if deg6 then 1 else 4 - (if adjL then 1 else 0) - (if adjR then 1 else 0) - (if sAdj then 1 else 0) - (if rAdj then 1 else 0)
          m5iR_gidOf lf l4 1 (frozenInit c1) < m5i_NG ∧
          poolLeBool DP10.leBool ((m5i_table iid).poolAt (m5iR_gidOf lf l4 1 (frozenInit c1)))
            (poolBridgeMid5ToRun has_sL c1.hasL adjL adjR sAdj rAdj extU5 c1.qExt (m5i_open6 iid l4 lf has_sL)) = true) ∧
        (∀ s : FrozenState,
          (s.rClosed = 0 ∧ s.rTele = 0 ∧ s.has60 = false ∧ s.age = 0 ∧ s.atR.val = 0) →
          m5iR_gidOf lf l4 r4 s < m5i_NG → rf = decide (s.prev = .st2) →
          (em_out = 0 → poolLeBool DP13.leBool A
            (poolExtractRunToFrontier (decide (2 ≤ r4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0
              ((m5i_table iid).poolAt (m5iR_gidOf lf l4 r4 s))) = true) ∧
          (em_out = 1 → poolLeBool DP13.leBool A
            (poolExtractRunToFrontier (decide (2 ≤ r4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false true 0
              ((m5i_table iid).poolAt (m5iR_gidOf lf l4 r4 s))) = true) ∧
          (em_out = 2 → poolLeBool DP13.leBool A
            (poolExtractRunToM1In (decide (2 ≤ r4)) s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false
              ((m5i_table iid).poolAt (m5iR_gidOf lf l4 r4 s))) = true)) := by
  have hc := m5i_edgeFast_all eid heid
  unfold m5i_checkEdgeFast at hc; rw [he] at hc; dsimp only at hc
  simp only [hcid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hiid, hpout_lt⟩, hpin⟩, hem⟩, hisf⟩, hokOut⟩, hokItems⟩ := hc.1
  have hokRTgt := hc.2
  have hcid_b : 311 ≤ cid ∧ cid ≤ 327 := by unfold m5i_isCid at hcid; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcid; exact hcid
  cases hpo : poolGet pid_out with
  | mk jp tLo =>
    cases jp with
    | m1 _ => rw [hpo] at hokOut; cases hokOut
    | std A =>
      cases tLo with
      | false => rw [hpo] at hokOut; cases hokOut
      | true =>
        have hA : poolGetStd13 pid_out = A := by unfold poolGetStd13; rw [hpo]
        refine ⟨hiid, hpin, hem, hisf, A, rfl, fun lf rf l4 r4 hcan => ?_⟩
        obtain ⟨hl4_lo, hl4_hi, hr4_lo, hr4_hi⟩ := m5iCanon_bounds hcan
        have hitem_mem : (lf, rf, l4, r4) ∈ m5i_cidItems.get (cid - 311) := by
          have h1 := m5i_canon_all (cid - 311) (by omega); unfold m5i_checkCanonItemOne at h1
          have h2 := List.all_eq_true.mp h1 lf (by cases lf <;> simp)
          have h3 := List.all_eq_true.mp h2 rf (by cases rf <;> simp)
          have h4 := List.all_eq_true.mp h3 l4 (List.mem_range.mpr (by omega))
          have h5 := List.all_eq_true.mp h4 r4 (List.mem_range.mpr (by omega))
          rw [show 311 + (cid - 311) = cid by omega, hcan] at h5
          simpa only [beq_self_eq_true, ↓reduceIte, List.elem_eq_mem, decide_eq_true_eq] using h5
        have hit := List.all_eq_true.mp hokItems (lf, rf, l4, r4) hitem_mem
        dsimp only at hit; simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
        obtain ⟨⟨⟨_, _⟩, hrmax⟩, hj_lbr⟩ := hit
        have hkey_lbr := bsearchT16_24_sound hj_lbr
        have hlbr := m5i_lbr_all _ hj_lbr
        unfold m5i_checkLBrAt at hlbr; dsimp only at hlbr; rw [hkey_lbr] at hlbr
        have hdec_lf : ((m5i_edgeIid.get eid * 48 + l4 * 2 + (if lf then 1 else 0)) % 2 == 1) = lf := by
          cases lf
          · change ((m5i_edgeIid.get eid * 48 + l4 * 2 + 0) % 2 == 1) = false
            rw [show (m5i_edgeIid.get eid * 48 + l4 * 2 + 0) % 2 = 0 by omega]; rfl
          · change ((m5i_edgeIid.get eid * 48 + l4 * 2 + 1) % 2 == 1) = true
            rw [show (m5i_edgeIid.get eid * 48 + l4 * 2 + 1) % 2 = 1 by omega]; rfl
        have hdec_l4 : ((m5i_edgeIid.get eid * 48 + l4 * 2 + (if lf then 1 else 0)) / 2) % 24 = l4 := by
          cases lf <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        have hdec_iid : (m5i_edgeIid.get eid * 48 + l4 * 2 + (if lf then 1 else 0)) / 48 = m5i_edgeIid.get eid := by
          cases lf <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        rw [hdec_lf, hdec_l4, hdec_iid] at hlbr
        rw [Bool.and_eq_true] at hlbr
        obtain ⟨hokL, hokBr⟩ := hlbr
        refine ⟨hl4_lo, hl4_hi, hr4_lo, hr4_hi, hrmax, ?_, ?_, ?_⟩
        · intro s hz hlt hlf
          set g := m5iL_gidOf l4 s
          have hglt : g < m5i_NG := lt_trans hlt (by decide : m5iL_NG < m5i_NG)
          obtain ⟨hph, hl_e, hs_e⟩ := m5iL_decode hlt hl4_hi hz
          have hg_mem : g ∈ m5i_lBucket.get (l4 * 2 + (if lf then 1 else 0)) := by
            have ht := m5i_tgt_all g hglt; unfold m5i_checkTgtOne at ht; rw [hph, hl_e, hs_e] at ht
            simp only [beq_self_eq_true, ↓reduceIte, ← hlf, List.elem_eq_mem, decide_eq_true_eq] at ht; exact ht
          have hg_ok := List.all_eq_true.mp hokL g hg_mem; rw [hs_e] at hg_ok
          have hne_p : m5i_nodePool (m5i_edgeIid.get eid) g ≠ 0 := fun h0 => by simp [h0] at hg_ok
          simp only [beq_iff_eq, hne_p, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hg_ok
          have hj_eq := bsearchT16_24_sound hg_ok.2
          have hres := m5i_checkExtO6At_sound hg_ok.2 hg_ok.1.1 hg_ok.1.2 hj_eq
          rw [m5i_table, mkFixTableV2_poolAt hglt]; exact hres
        · intro has_sL adjL adjR sAdj rAdj deg6 c1 hc3 hsA hrA hdeg6 hne_o6
          have hc1 := List.all_eq_true.mp hokBr c1 (mem_allCols5 hc3)
          rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc1
          refine ⟨hc1.1.1, ?_⟩
          by_cases hpd0 : m5i_nodePool (m5i_edgeIid.get eid) (m5iR_gidOf lf l4 1 (frozenInit c1)) = 0
          · rw [m5i_table, mkFixTableV2_poolAt hc1.1.1, hpd0, m5i_pools0]
            exact poolLeBool_sink_poolI m5i_vecs0 _
          · have hbr := hc1.2
            simp only [beq_iff_eq, hpd0, ↓reduceIte] at hbr
            have hs1 := List.all_eq_true.mp hbr has_sL (by cases has_sL <;> simp)
            have hne_b : (m5i_o6PoolsI.get (m5i_o6PidOf (m5i_edgeIid.get eid) l4 lf has_sL)).isEmpty = false := by
              cases heq : m5i_o6PoolsI.get (m5i_o6PidOf (m5i_edgeIid.get eid) l4 lf has_sL) with
              | nil => exact absurd (by simp [m5i_open6, decodePoolI6, heq]) hne_o6
              | cons _ _ => rfl
            simp only [hne_b, Bool.false_eq_true, ↓reduceIte] at hs1
            have h1 := List.all_eq_true.mp hs1 adjL (by cases adjL <;> simp)
            have h2 := List.all_eq_true.mp h1 adjR (by cases adjR <;> simp)
            have h3 := List.all_eq_true.mp h2 sAdj (by cases sAdj <;> simp)
            have h4 := List.all_eq_true.mp h3 rAdj (by cases rAdj <;> simp)
            have h5 := List.all_eq_true.mp h4 deg6 (by cases deg6 <;> simp)
            have hguard : ((sAdj && !has_sL) || (rAdj && !c1.hasL) || (deg6 && !(has_sL && c1.hasL && adjL && adjR && sAdj && rAdj))) = false := by
              clear * - hsA hrA hdeg6; cases has_sL <;> cases hcl : c1.hasL <;> cases adjL <;> cases adjR <;> cases sAdj <;> cases rAdj <;> cases deg6 <;> simp_all
            simp only [hguard, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h5
            have hj_eq := bsearchT16_24_sound h5.2
            have hext_lt : (if deg6 = true then 1 else 4 - (if adjL = true then 1 else 0) - (if adjR = true then 1 else 0) - (if sAdj = true then 1 else 0) - if rAdj = true then 1 else 0) < 5 := by
              cases deg6 <;> cases adjL <;> cases adjR <;> cases sAdj <;> cases rAdj <;> decide
            have hq_lt : c1.qExt < 2 := by cases c1 <;> decide
            rw [m5i_table, mkFixTableV2_poolAt hc1.1.1]
            exact m5i_checkBrAt_sound h5.2 hext_lt hq_lt h5.1 hc1.1.2 hj_eq
        · intro s hz hlt hrf
          set g := m5iR_gidOf lf l4 r4 s
          obtain ⟨hph, hlf_e, hl_e, hr_e, hs_e⟩ := m5iR_decode hlt hl4_hi hr4_hi hz
          have hg_mem : g ∈ m5i_rTgt.get (cid - 311) := by
            have ht := m5i_tgt_all g hlt; unfold m5i_checkTgtOne at ht; rw [hph, hlf_e, hl_e, hr_e, hs_e] at ht
            have hrf_e : ((stripLB s).prev == .st2) = rf := by rw [hrf]; change (s.prev == .st2) = _; cases s.prev <;> rfl
            simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hrf_e, hcan, List.elem_eq_mem, decide_eq_true_eq] at ht; exact ht
          have h1 := List.all_eq_true.mp hokRTgt g hg_mem; rw [hr_e, hs_e] at h1
          have hne_p : m5i_nodePool (m5i_edgeIid.get eid) g ≠ 0 := fun h0 => by simp [h0] at h1
          simp only [hne_p, ↓reduceIte] at h1
          set kind : Nat := if em_out = 2 then 2 else if em_out = 1 then 1 else 0
          have hkind_le : kind ≤ 2 := by change (if em_out = 2 then 2 else if em_out = 1 then 1 else 0) ≤ 2; split_ifs <;> omega
          have hres := m5i_extByVExt_sound hkind_le hpout_lt h1
          rw [hA] at hres; rw [m5i_table, mkFixTableV2_poolAt hlt]
          have hpp : (stripLB s).prevPrev.hasR = s.prevPrev.hasR := rfl
          have hpR : (stripLB s).prev.hasR = s.prev.hasR := rfl
          have hpL : (stripLB s).prev.hasL = s.prev.hasL := rfl
          have hm' : (stripLB s).merged = s.merged := rfl
          rw [hpp, hpR, hpL, hm'] at hres
          refine ⟨fun h0 => hres.1 (by simp [kind, h0]), fun h1' => hres.2.1 (by simp [kind, h1']), fun h2' => hres.2.2 (by simp [kind, h2'])⟩

end Erdos1066.Lower19_72.CertRuleM5i
