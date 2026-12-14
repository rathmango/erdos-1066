module

public import Erdos1066.Lower19_72_CertRule_Ch2B_Chk0
public import Erdos1066.Lower19_72_CertRule_Ch2B_Chk1
public import Erdos1066.Lower19_72_CertRule_Ch2B_Chk2
public import Erdos1066.Lower19_72_CertRule_Ch2B_Chk3

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleCh2B

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPM1 (DP14)
open Erdos1066.Lower19_72.DPRun (DP10 State10)
open Erdos1066.Lower19_72.DPBridge
open Erdos1066.Lower19_72.DPRuleCheck hiding poolCloseS13 poolChargeXp13 poolStepPlain13
open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterCertRunner
open Erdos1066.Lower19_72.OuterWindowTrans
open Erdos1066.Lower19_72.OuterRunFix
open Erdos1066.Lower19_72.OuterMergedT
open Erdos1066.Lower19_72.OuterV10Exec
open Erdos1066.Lower19_72.OuterClassifyGeom
open Erdos1066.Lower19_72.CertRule
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleFastV2

set_option linter.unreachableTactic false
set_option maxRecDepth 200000

private theorem ch2B_meta_all : ∀ i < 17488, (ch2B_checkMetaOne) i = true := fun i hi =>
  if h : i < 8754 then
    if h : i < 4378 then
      if h : i < 1990 then
        (if h : i < 796 then (if h : i < 398 then checkRangeFast_sound ch2B_meta_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_1 (by omega) (by omega)) else (if h : i < 1194 then checkRangeFast_sound ch2B_meta_chk_2 (by omega) (by omega) else (if h : i < 1592 then checkRangeFast_sound ch2B_meta_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_4 (by omega) (by omega))))
      else
        (if h : i < 3184 then (if h : i < 2388 then checkRangeFast_sound ch2B_meta_chk_5 (by omega) (by omega) else (if h : i < 2786 then checkRangeFast_sound ch2B_meta_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_7 (by omega) (by omega))) else (if h : i < 3582 then checkRangeFast_sound ch2B_meta_chk_8 (by omega) (by omega) else (if h : i < 3980 then checkRangeFast_sound ch2B_meta_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_10 (by omega) (by omega))))
    else
      if h : i < 6368 then
        (if h : i < 5174 then (if h : i < 4776 then checkRangeFast_sound ch2B_meta_chk_11 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_12 (by omega) (by omega)) else (if h : i < 5572 then checkRangeFast_sound ch2B_meta_chk_13 (by omega) (by omega) else (if h : i < 5970 then checkRangeFast_sound ch2B_meta_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_15 (by omega) (by omega))))
      else
        (if h : i < 7562 then (if h : i < 6766 then checkRangeFast_sound ch2B_meta_chk_16 (by omega) (by omega) else (if h : i < 7164 then checkRangeFast_sound ch2B_meta_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_18 (by omega) (by omega))) else (if h : i < 7960 then checkRangeFast_sound ch2B_meta_chk_19 (by omega) (by omega) else (if h : i < 8357 then checkRangeFast_sound ch2B_meta_chk_20 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_21 (by omega) (by omega))))
  else
    if h : i < 13121 then
      if h : i < 10739 then
        (if h : i < 9548 then (if h : i < 9151 then checkRangeFast_sound ch2B_meta_chk_22 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_23 (by omega) (by omega)) else (if h : i < 9945 then checkRangeFast_sound ch2B_meta_chk_24 (by omega) (by omega) else (if h : i < 10342 then checkRangeFast_sound ch2B_meta_chk_25 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_26 (by omega) (by omega))))
      else
        (if h : i < 11930 then (if h : i < 11136 then checkRangeFast_sound ch2B_meta_chk_27 (by omega) (by omega) else (if h : i < 11533 then checkRangeFast_sound ch2B_meta_chk_28 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_29 (by omega) (by omega))) else (if h : i < 12327 then checkRangeFast_sound ch2B_meta_chk_30 (by omega) (by omega) else (if h : i < 12724 then checkRangeFast_sound ch2B_meta_chk_31 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_32 (by omega) (by omega))))
    else
      if h : i < 15106 then
        (if h : i < 13915 then (if h : i < 13518 then checkRangeFast_sound ch2B_meta_chk_33 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_34 (by omega) (by omega)) else (if h : i < 14312 then checkRangeFast_sound ch2B_meta_chk_35 (by omega) (by omega) else (if h : i < 14709 then checkRangeFast_sound ch2B_meta_chk_36 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_37 (by omega) (by omega))))
      else
        (if h : i < 16297 then (if h : i < 15503 then checkRangeFast_sound ch2B_meta_chk_38 (by omega) (by omega) else (if h : i < 15900 then checkRangeFast_sound ch2B_meta_chk_39 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_40 (by omega) (by omega))) else (if h : i < 16694 then checkRangeFast_sound ch2B_meta_chk_41 (by omega) (by omega) else (if h : i < 17091 then checkRangeFast_sound ch2B_meta_chk_42 (by omega) (by omega) else checkRangeFast_sound ch2B_meta_chk_43 (by omega) (by omega))))

private theorem ch2B_tgt_all : ∀ i < 17488, (ch2B_checkTgtOne) i = true := fun i hi =>
  if h : i < 8745 then
    if h : i < 3975 then
      (if h : i < 1590 then (if h : i < 795 then checkRangeFast_sound ch2B_tgt_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2B_tgt_chk_1 (by omega) (by omega)) else (if h : i < 2385 then checkRangeFast_sound ch2B_tgt_chk_2 (by omega) (by omega) else (if h : i < 3180 then checkRangeFast_sound ch2B_tgt_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2B_tgt_chk_4 (by omega) (by omega))))
    else
      (if h : i < 6360 then (if h : i < 4770 then checkRangeFast_sound ch2B_tgt_chk_5 (by omega) (by omega) else (if h : i < 5565 then checkRangeFast_sound ch2B_tgt_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2B_tgt_chk_7 (by omega) (by omega))) else (if h : i < 7155 then checkRangeFast_sound ch2B_tgt_chk_8 (by omega) (by omega) else (if h : i < 7950 then checkRangeFast_sound ch2B_tgt_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2B_tgt_chk_10 (by omega) (by omega))))
  else
    if h : i < 12720 then
      (if h : i < 10335 then (if h : i < 9540 then checkRangeFast_sound ch2B_tgt_chk_11 (by omega) (by omega) else checkRangeFast_sound ch2B_tgt_chk_12 (by omega) (by omega)) else (if h : i < 11130 then checkRangeFast_sound ch2B_tgt_chk_13 (by omega) (by omega) else (if h : i < 11925 then checkRangeFast_sound ch2B_tgt_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2B_tgt_chk_15 (by omega) (by omega))))
    else
      (if h : i < 15105 then (if h : i < 13515 then checkRangeFast_sound ch2B_tgt_chk_16 (by omega) (by omega) else (if h : i < 14310 then checkRangeFast_sound ch2B_tgt_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2B_tgt_chk_18 (by omega) (by omega))) else (if h : i < 15900 then checkRangeFast_sound ch2B_tgt_chk_19 (by omega) (by omega) else (if h : i < 16694 then checkRangeFast_sound ch2B_tgt_chk_20 (by omega) (by omega) else checkRangeFast_sound ch2B_tgt_chk_21 (by omega) (by omega))))

private theorem ch2B_outPool_all : ∀ i < 2553, (ch2B_checkOutPoolOne) i = true := fun i hi =>
  if h : i < 1161 then
    (if h : i < 465 then (if h : i < 233 then checkRangeFast_sound ch2B_outPool_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2B_outPool_chk_1 (by omega) (by omega)) else (if h : i < 697 then checkRangeFast_sound ch2B_outPool_chk_2 (by omega) (by omega) else (if h : i < 929 then checkRangeFast_sound ch2B_outPool_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2B_outPool_chk_4 (by omega) (by omega))))
  else
    (if h : i < 1857 then (if h : i < 1393 then checkRangeFast_sound ch2B_outPool_chk_5 (by omega) (by omega) else (if h : i < 1625 then checkRangeFast_sound ch2B_outPool_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2B_outPool_chk_7 (by omega) (by omega))) else (if h : i < 2089 then checkRangeFast_sound ch2B_outPool_chk_8 (by omega) (by omega) else (if h : i < 2321 then checkRangeFast_sound ch2B_outPool_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2B_outPool_chk_10 (by omega) (by omega))))

private theorem ch2B_stbl_all : ∀ i < 57, (checkStepTblRow ch2B_stMap ch2B_rcps ch2B_stepTbl ch2B_Ns) i = true := fun i hi =>
  (if h : i < 30 then (if h : i < 10 then checkRangeFast_sound ch2B_stbl_chk_0 (by omega) (by omega) else (if h : i < 20 then checkRangeFast_sound ch2B_stbl_chk_1 (by omega) (by omega) else checkRangeFast_sound ch2B_stbl_chk_2 (by omega) (by omega))) else (if h : i < 39 then checkRangeFast_sound ch2B_stbl_chk_3 (by omega) (by omega) else (if h : i < 48 then checkRangeFast_sound ch2B_stbl_chk_4 (by omega) (by omega) else checkRangeFast_sound ch2B_stbl_chk_5 (by omega) (by omega))))

private theorem ch2B_exttbl_all : ∀ i < 192, (ch2B_checkExtTblRow) i = true := fun i hi =>
  if h : i < 96 then
    (if h : i < 48 then (if h : i < 16 then checkRangeFast_sound ch2B_exttbl_chk_0 (by omega) (by omega) else (if h : i < 32 then checkRangeFast_sound ch2B_exttbl_chk_1 (by omega) (by omega) else checkRangeFast_sound ch2B_exttbl_chk_2 (by omega) (by omega))) else (if h : i < 64 then checkRangeFast_sound ch2B_exttbl_chk_3 (by omega) (by omega) else (if h : i < 80 then checkRangeFast_sound ch2B_exttbl_chk_4 (by omega) (by omega) else checkRangeFast_sound ch2B_exttbl_chk_5 (by omega) (by omega))))
  else
    (if h : i < 144 then (if h : i < 112 then checkRangeFast_sound ch2B_exttbl_chk_6 (by omega) (by omega) else (if h : i < 128 then checkRangeFast_sound ch2B_exttbl_chk_7 (by omega) (by omega) else checkRangeFast_sound ch2B_exttbl_chk_8 (by omega) (by omega))) else (if h : i < 160 then checkRangeFast_sound ch2B_exttbl_chk_9 (by omega) (by omega) else (if h : i < 176 then checkRangeFast_sound ch2B_exttbl_chk_10 (by omega) (by omega) else checkRangeFast_sound ch2B_exttbl_chk_11 (by omega) (by omega))))

private theorem ch2B_vst_all_0 : ∀ i < 55834, (checkVStepAt ch2B_Ns ch2B_Nrcp ch2B_vecs ch2B_stepTbl ch2B_vStep) i = true := fun i hi =>
        if h : i < 27689 then
          if h : i < 11966 then
            if h : i < 5551 then
              if h : i < 2423 then
                if h : i < 1092 then
                  if h : i < 460 then
                    (if h : i < 183 then (if h : i < 80 then (if h : i < 30 then checkRangeFast_sound ch2B_vst_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1 (by omega) (by omega)) else (if h : i < 141 then checkRangeFast_sound ch2B_vst_chk_2 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3 (by omega) (by omega))) else (if h : i < 320 then (if h : i < 262 then checkRangeFast_sound ch2B_vst_chk_4 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_5 (by omega) (by omega)) else (if h : i < 384 then checkRangeFast_sound ch2B_vst_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_7 (by omega) (by omega))))
                  else
                    if h : i < 745 then
                      (if h : i < 604 then (if h : i < 518 then checkRangeFast_sound ch2B_vst_chk_8 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_9 (by omega) (by omega)) else (if h : i < 681 then checkRangeFast_sound ch2B_vst_chk_10 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_11 (by omega) (by omega)))
                    else
                      (if h : i < 891 then (if h : i < 794 then checkRangeFast_sound ch2B_vst_chk_12 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_13 (by omega) (by omega)) else (if h : i < 946 then checkRangeFast_sound ch2B_vst_chk_14 (by omega) (by omega) else (if h : i < 1014 then checkRangeFast_sound ch2B_vst_chk_15 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_16 (by omega) (by omega))))
                else
                  if h : i < 1717 then
                    if h : i < 1346 then
                      (if h : i < 1200 then (if h : i < 1147 then checkRangeFast_sound ch2B_vst_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_18 (by omega) (by omega)) else (if h : i < 1264 then checkRangeFast_sound ch2B_vst_chk_19 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_20 (by omega) (by omega)))
                    else
                      (if h : i < 1510 then (if h : i < 1446 then checkRangeFast_sound ch2B_vst_chk_21 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_22 (by omega) (by omega)) else (if h : i < 1598 then checkRangeFast_sound ch2B_vst_chk_23 (by omega) (by omega) else (if h : i < 1681 then checkRangeFast_sound ch2B_vst_chk_24 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_25 (by omega) (by omega))))
                  else
                    if h : i < 1958 then
                      (if h : i < 1771 then (if h : i < 1760 then checkRangeFast_sound ch2B_vst_chk_26 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_27 (by omega) (by omega)) else (if h : i < 1851 then checkRangeFast_sound ch2B_vst_chk_28 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_29 (by omega) (by omega)))
                    else
                      (if h : i < 2130 then (if h : i < 2033 then checkRangeFast_sound ch2B_vst_chk_30 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_31 (by omega) (by omega)) else (if h : i < 2222 then checkRangeFast_sound ch2B_vst_chk_32 (by omega) (by omega) else (if h : i < 2311 then checkRangeFast_sound ch2B_vst_chk_33 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_34 (by omega) (by omega))))
              else
                if h : i < 3956 then
                  if h : i < 3129 then
                    (if h : i < 2754 then (if h : i < 2582 then (if h : i < 2514 then checkRangeFast_sound ch2B_vst_chk_35 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_36 (by omega) (by omega)) else (if h : i < 2659 then checkRangeFast_sound ch2B_vst_chk_37 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_38 (by omega) (by omega))) else (if h : i < 2956 then (if h : i < 2856 then checkRangeFast_sound ch2B_vst_chk_39 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_40 (by omega) (by omega)) else (if h : i < 3035 then checkRangeFast_sound ch2B_vst_chk_41 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_42 (by omega) (by omega))))
                  else
                    if h : i < 3477 then
                      (if h : i < 3322 then (if h : i < 3220 then checkRangeFast_sound ch2B_vst_chk_43 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_44 (by omega) (by omega)) else (if h : i < 3415 then checkRangeFast_sound ch2B_vst_chk_45 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_46 (by omega) (by omega)))
                    else
                      (if h : i < 3608 then (if h : i < 3538 then checkRangeFast_sound ch2B_vst_chk_47 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_48 (by omega) (by omega)) else (if h : i < 3736 then checkRangeFast_sound ch2B_vst_chk_49 (by omega) (by omega) else (if h : i < 3849 then checkRangeFast_sound ch2B_vst_chk_50 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_51 (by omega) (by omega))))
                else
                  if h : i < 4673 then
                    if h : i < 4333 then
                      (if h : i < 4107 then (if h : i < 4050 then checkRangeFast_sound ch2B_vst_chk_52 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_53 (by omega) (by omega)) else (if h : i < 4209 then checkRangeFast_sound ch2B_vst_chk_54 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_55 (by omega) (by omega)))
                    else
                      (if h : i < 4525 then (if h : i < 4436 then checkRangeFast_sound ch2B_vst_chk_56 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_57 (by omega) (by omega)) else (if h : i < 4580 then checkRangeFast_sound ch2B_vst_chk_58 (by omega) (by omega) else (if h : i < 4621 then checkRangeFast_sound ch2B_vst_chk_59 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_60 (by omega) (by omega))))
                  else
                    if h : i < 5033 then
                      (if h : i < 4827 then (if h : i < 4720 then checkRangeFast_sound ch2B_vst_chk_61 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_62 (by omega) (by omega)) else (if h : i < 4929 then checkRangeFast_sound ch2B_vst_chk_63 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_64 (by omega) (by omega)))
                    else
                      (if h : i < 5217 then (if h : i < 5137 then checkRangeFast_sound ch2B_vst_chk_65 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_66 (by omega) (by omega)) else (if h : i < 5333 then checkRangeFast_sound ch2B_vst_chk_67 (by omega) (by omega) else (if h : i < 5454 then checkRangeFast_sound ch2B_vst_chk_68 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_69 (by omega) (by omega))))
            else
              if h : i < 8864 then
                if h : i < 7180 then
                  if h : i < 6257 then
                    (if h : i < 5888 then (if h : i < 5753 then (if h : i < 5660 then checkRangeFast_sound ch2B_vst_chk_70 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_71 (by omega) (by omega)) else (if h : i < 5842 then checkRangeFast_sound ch2B_vst_chk_72 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_73 (by omega) (by omega))) else (if h : i < 6001 then (if h : i < 5941 then checkRangeFast_sound ch2B_vst_chk_74 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_75 (by omega) (by omega)) else (if h : i < 6128 then checkRangeFast_sound ch2B_vst_chk_76 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_77 (by omega) (by omega))))
                  else
                    if h : i < 6632 then
                      (if h : i < 6431 then (if h : i < 6347 then checkRangeFast_sound ch2B_vst_chk_78 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_79 (by omega) (by omega)) else (if h : i < 6537 then checkRangeFast_sound ch2B_vst_chk_80 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_81 (by omega) (by omega)))
                    else
                      (if h : i < 6867 then (if h : i < 6765 then checkRangeFast_sound ch2B_vst_chk_82 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_83 (by omega) (by omega)) else (if h : i < 6967 then checkRangeFast_sound ch2B_vst_chk_84 (by omega) (by omega) else (if h : i < 7064 then checkRangeFast_sound ch2B_vst_chk_85 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_86 (by omega) (by omega))))
                else
                  if h : i < 7937 then
                    if h : i < 7427 then
                      (if h : i < 7336 then (if h : i < 7245 then checkRangeFast_sound ch2B_vst_chk_87 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_88 (by omega) (by omega)) else (if h : i < 7383 then checkRangeFast_sound ch2B_vst_chk_89 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_90 (by omega) (by omega)))
                    else
                      (if h : i < 7619 then (if h : i < 7511 then checkRangeFast_sound ch2B_vst_chk_91 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_92 (by omega) (by omega)) else (if h : i < 7736 then checkRangeFast_sound ch2B_vst_chk_93 (by omega) (by omega) else (if h : i < 7836 then checkRangeFast_sound ch2B_vst_chk_94 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_95 (by omega) (by omega))))
                  else
                    if h : i < 8361 then
                      (if h : i < 8146 then (if h : i < 8023 then checkRangeFast_sound ch2B_vst_chk_96 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_97 (by omega) (by omega)) else (if h : i < 8257 then checkRangeFast_sound ch2B_vst_chk_98 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_99 (by omega) (by omega)))
                    else
                      (if h : i < 8603 then (if h : i < 8487 then checkRangeFast_sound ch2B_vst_chk_100 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_101 (by omega) (by omega)) else (if h : i < 8698 then checkRangeFast_sound ch2B_vst_chk_102 (by omega) (by omega) else (if h : i < 8787 then checkRangeFast_sound ch2B_vst_chk_103 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_104 (by omega) (by omega))))
              else
                if h : i < 10363 then
                  if h : i < 9393 then
                    (if h : i < 9034 then (if h : i < 8934 then (if h : i < 8908 then checkRangeFast_sound ch2B_vst_chk_105 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_106 (by omega) (by omega)) else (if h : i < 8991 then checkRangeFast_sound ch2B_vst_chk_107 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_108 (by omega) (by omega))) else (if h : i < 9196 then (if h : i < 9101 then checkRangeFast_sound ch2B_vst_chk_109 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_110 (by omega) (by omega)) else (if h : i < 9298 then checkRangeFast_sound ch2B_vst_chk_111 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_112 (by omega) (by omega))))
                  else
                    if h : i < 9828 then
                      (if h : i < 9610 then (if h : i < 9512 then checkRangeFast_sound ch2B_vst_chk_113 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_114 (by omega) (by omega)) else (if h : i < 9700 then checkRangeFast_sound ch2B_vst_chk_115 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_116 (by omega) (by omega)))
                    else
                      (if h : i < 10038 then (if h : i < 9936 then checkRangeFast_sound ch2B_vst_chk_117 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_118 (by omega) (by omega)) else (if h : i < 10165 then checkRangeFast_sound ch2B_vst_chk_119 (by omega) (by omega) else (if h : i < 10251 then checkRangeFast_sound ch2B_vst_chk_120 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_121 (by omega) (by omega))))
                else
                  if h : i < 11022 then
                    if h : i < 10663 then
                      (if h : i < 10522 then (if h : i < 10456 then checkRangeFast_sound ch2B_vst_chk_122 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_123 (by omega) (by omega)) else (if h : i < 10603 then checkRangeFast_sound ch2B_vst_chk_124 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_125 (by omega) (by omega)))
                    else
                      (if h : i < 10763 then (if h : i < 10693 then checkRangeFast_sound ch2B_vst_chk_126 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_127 (by omega) (by omega)) else (if h : i < 10839 then checkRangeFast_sound ch2B_vst_chk_128 (by omega) (by omega) else (if h : i < 10922 then checkRangeFast_sound ch2B_vst_chk_129 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_130 (by omega) (by omega))))
                  else
                    if h : i < 11445 then
                      (if h : i < 11222 then (if h : i < 11120 then checkRangeFast_sound ch2B_vst_chk_131 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_132 (by omega) (by omega)) else (if h : i < 11319 then checkRangeFast_sound ch2B_vst_chk_133 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_134 (by omega) (by omega)))
                    else
                      (if h : i < 11656 then (if h : i < 11534 then checkRangeFast_sound ch2B_vst_chk_135 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_136 (by omega) (by omega)) else (if h : i < 11771 then checkRangeFast_sound ch2B_vst_chk_137 (by omega) (by omega) else (if h : i < 11858 then checkRangeFast_sound ch2B_vst_chk_138 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_139 (by omega) (by omega))))
          else
            if h : i < 19497 then
              if h : i < 15550 then
                if h : i < 13752 then
                  if h : i < 12762 then
                    (if h : i < 12429 then (if h : i < 12202 then (if h : i < 12084 then checkRangeFast_sound ch2B_vst_chk_140 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_141 (by omega) (by omega)) else (if h : i < 12335 then checkRangeFast_sound ch2B_vst_chk_142 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_143 (by omega) (by omega))) else (if h : i < 12609 then (if h : i < 12521 then checkRangeFast_sound ch2B_vst_chk_144 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_145 (by omega) (by omega)) else (if h : i < 12656 then checkRangeFast_sound ch2B_vst_chk_146 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_147 (by omega) (by omega))))
                  else
                    if h : i < 13191 then
                      (if h : i < 12986 then (if h : i < 12867 then checkRangeFast_sound ch2B_vst_chk_148 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_149 (by omega) (by omega)) else (if h : i < 13096 then checkRangeFast_sound ch2B_vst_chk_150 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_151 (by omega) (by omega)))
                    else
                      (if h : i < 13425 then (if h : i < 13316 then checkRangeFast_sound ch2B_vst_chk_152 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_153 (by omega) (by omega)) else (if h : i < 13525 then checkRangeFast_sound ch2B_vst_chk_154 (by omega) (by omega) else (if h : i < 13620 then checkRangeFast_sound ch2B_vst_chk_155 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_156 (by omega) (by omega))))
                else
                  if h : i < 14644 then
                    if h : i < 14199 then
                      (if h : i < 13969 then (if h : i < 13855 then checkRangeFast_sound ch2B_vst_chk_157 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_158 (by omega) (by omega)) else (if h : i < 14082 then checkRangeFast_sound ch2B_vst_chk_159 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_160 (by omega) (by omega)))
                    else
                      (if h : i < 14399 then (if h : i < 14303 then checkRangeFast_sound ch2B_vst_chk_161 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_162 (by omega) (by omega)) else (if h : i < 14497 then checkRangeFast_sound ch2B_vst_chk_163 (by omega) (by omega) else (if h : i < 14582 then checkRangeFast_sound ch2B_vst_chk_164 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_165 (by omega) (by omega))))
                  else
                    if h : i < 15017 then
                      (if h : i < 14802 then (if h : i < 14729 then checkRangeFast_sound ch2B_vst_chk_166 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_167 (by omega) (by omega)) else (if h : i < 14904 then checkRangeFast_sound ch2B_vst_chk_168 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_169 (by omega) (by omega)))
                    else
                      (if h : i < 15241 then (if h : i < 15143 then checkRangeFast_sound ch2B_vst_chk_170 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_171 (by omega) (by omega)) else (if h : i < 15336 then checkRangeFast_sound ch2B_vst_chk_172 (by omega) (by omega) else (if h : i < 15435 then checkRangeFast_sound ch2B_vst_chk_173 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_174 (by omega) (by omega))))
              else
                if h : i < 17420 then
                  if h : i < 16469 then
                    (if h : i < 16013 then (if h : i < 15786 then (if h : i < 15666 then checkRangeFast_sound ch2B_vst_chk_175 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_176 (by omega) (by omega)) else (if h : i < 15896 then checkRangeFast_sound ch2B_vst_chk_177 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_178 (by omega) (by omega))) else (if h : i < 16255 then (if h : i < 16137 then checkRangeFast_sound ch2B_vst_chk_179 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_180 (by omega) (by omega)) else (if h : i < 16367 then checkRangeFast_sound ch2B_vst_chk_181 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_182 (by omega) (by omega))))
                  else
                    if h : i < 16847 then
                      (if h : i < 16664 then (if h : i < 16564 then checkRangeFast_sound ch2B_vst_chk_183 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_184 (by omega) (by omega)) else (if h : i < 16736 then checkRangeFast_sound ch2B_vst_chk_185 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_186 (by omega) (by omega)))
                    else
                      (if h : i < 17069 then (if h : i < 16950 then checkRangeFast_sound ch2B_vst_chk_187 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_188 (by omega) (by omega)) else (if h : i < 17183 then checkRangeFast_sound ch2B_vst_chk_189 (by omega) (by omega) else (if h : i < 17300 then checkRangeFast_sound ch2B_vst_chk_190 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_191 (by omega) (by omega))))
                else
                  if h : i < 18489 then
                    if h : i < 17912 then
                      (if h : i < 17676 then (if h : i < 17552 then checkRangeFast_sound ch2B_vst_chk_192 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_193 (by omega) (by omega)) else (if h : i < 17794 then checkRangeFast_sound ch2B_vst_chk_194 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_195 (by omega) (by omega)))
                    else
                      (if h : i < 18142 then (if h : i < 18028 then checkRangeFast_sound ch2B_vst_chk_196 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_197 (by omega) (by omega)) else (if h : i < 18255 then checkRangeFast_sound ch2B_vst_chk_198 (by omega) (by omega) else (if h : i < 18385 then checkRangeFast_sound ch2B_vst_chk_199 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_200 (by omega) (by omega))))
                  else
                    if h : i < 18908 then
                      (if h : i < 18664 then (if h : i < 18580 then checkRangeFast_sound ch2B_vst_chk_201 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_202 (by omega) (by omega)) else (if h : i < 18787 then checkRangeFast_sound ch2B_vst_chk_203 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_204 (by omega) (by omega)))
                    else
                      (if h : i < 19124 then (if h : i < 19002 then checkRangeFast_sound ch2B_vst_chk_205 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_206 (by omega) (by omega)) else (if h : i < 19237 then checkRangeFast_sound ch2B_vst_chk_207 (by omega) (by omega) else (if h : i < 19354 then checkRangeFast_sound ch2B_vst_chk_208 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_209 (by omega) (by omega))))
            else
              if h : i < 23521 then
                if h : i < 21475 then
                  if h : i < 20352 then
                    (if h : i < 19926 then (if h : i < 19727 then (if h : i < 19618 then checkRangeFast_sound ch2B_vst_chk_210 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_211 (by omega) (by omega)) else (if h : i < 19836 then checkRangeFast_sound ch2B_vst_chk_212 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_213 (by omega) (by omega))) else (if h : i < 20133 then (if h : i < 20030 then checkRangeFast_sound ch2B_vst_chk_214 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_215 (by omega) (by omega)) else (if h : i < 20243 then checkRangeFast_sound ch2B_vst_chk_216 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_217 (by omega) (by omega))))
                  else
                    if h : i < 20855 then
                      (if h : i < 20620 then (if h : i < 20506 then checkRangeFast_sound ch2B_vst_chk_218 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_219 (by omega) (by omega)) else (if h : i < 20749 then checkRangeFast_sound ch2B_vst_chk_220 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_221 (by omega) (by omega)))
                    else
                      (if h : i < 21124 then (if h : i < 20989 then checkRangeFast_sound ch2B_vst_chk_222 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_223 (by omega) (by omega)) else (if h : i < 21242 then checkRangeFast_sound ch2B_vst_chk_224 (by omega) (by omega) else (if h : i < 21350 then checkRangeFast_sound ch2B_vst_chk_225 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_226 (by omega) (by omega))))
                else
                  if h : i < 22470 then
                    if h : i < 21900 then
                      (if h : i < 21710 then (if h : i < 21595 then checkRangeFast_sound ch2B_vst_chk_227 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_228 (by omega) (by omega)) else (if h : i < 21810 then checkRangeFast_sound ch2B_vst_chk_229 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_230 (by omega) (by omega)))
                    else
                      (if h : i < 22136 then (if h : i < 22014 then checkRangeFast_sound ch2B_vst_chk_231 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_232 (by omega) (by omega)) else (if h : i < 22261 then checkRangeFast_sound ch2B_vst_chk_233 (by omega) (by omega) else (if h : i < 22363 then checkRangeFast_sound ch2B_vst_chk_234 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_235 (by omega) (by omega))))
                  else
                    if h : i < 22956 then
                      (if h : i < 22711 then (if h : i < 22600 then checkRangeFast_sound ch2B_vst_chk_236 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_237 (by omega) (by omega)) else (if h : i < 22840 then checkRangeFast_sound ch2B_vst_chk_238 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_239 (by omega) (by omega)))
                    else
                      (if h : i < 23160 then (if h : i < 23060 then checkRangeFast_sound ch2B_vst_chk_240 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_241 (by omega) (by omega)) else (if h : i < 23269 then checkRangeFast_sound ch2B_vst_chk_242 (by omega) (by omega) else (if h : i < 23385 then checkRangeFast_sound ch2B_vst_chk_243 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_244 (by omega) (by omega))))
              else
                if h : i < 25574 then
                  if h : i < 24565 then
                    if h : i < 24016 then
                      (if h : i < 23771 then (if h : i < 23636 then checkRangeFast_sound ch2B_vst_chk_245 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_246 (by omega) (by omega)) else (if h : i < 23892 then checkRangeFast_sound ch2B_vst_chk_247 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_248 (by omega) (by omega)))
                    else
                      (if h : i < 24239 then (if h : i < 24128 then checkRangeFast_sound ch2B_vst_chk_249 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_250 (by omega) (by omega)) else (if h : i < 24339 then checkRangeFast_sound ch2B_vst_chk_251 (by omega) (by omega) else (if h : i < 24450 then checkRangeFast_sound ch2B_vst_chk_252 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_253 (by omega) (by omega))))
                  else
                    if h : i < 25030 then
                      (if h : i < 24782 then (if h : i < 24667 then checkRangeFast_sound ch2B_vst_chk_254 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_255 (by omega) (by omega)) else (if h : i < 24899 then checkRangeFast_sound ch2B_vst_chk_256 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_257 (by omega) (by omega)))
                    else
                      (if h : i < 25250 then (if h : i < 25140 then checkRangeFast_sound ch2B_vst_chk_258 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_259 (by omega) (by omega)) else (if h : i < 25352 then checkRangeFast_sound ch2B_vst_chk_260 (by omega) (by omega) else (if h : i < 25455 then checkRangeFast_sound ch2B_vst_chk_261 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_262 (by omega) (by omega))))
                else
                  if h : i < 26645 then
                    if h : i < 26043 then
                      (if h : i < 25814 then (if h : i < 25704 then checkRangeFast_sound ch2B_vst_chk_263 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_264 (by omega) (by omega)) else (if h : i < 25915 then checkRangeFast_sound ch2B_vst_chk_265 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_266 (by omega) (by omega)))
                    else
                      (if h : i < 26267 then (if h : i < 26132 then checkRangeFast_sound ch2B_vst_chk_267 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_268 (by omega) (by omega)) else (if h : i < 26411 then checkRangeFast_sound ch2B_vst_chk_269 (by omega) (by omega) else (if h : i < 26528 then checkRangeFast_sound ch2B_vst_chk_270 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_271 (by omega) (by omega))))
                  else
                    if h : i < 27095 then
                      (if h : i < 26889 then (if h : i < 26775 then checkRangeFast_sound ch2B_vst_chk_272 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_273 (by omega) (by omega)) else (if h : i < 26982 then checkRangeFast_sound ch2B_vst_chk_274 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_275 (by omega) (by omega)))
                    else
                      (if h : i < 27373 then (if h : i < 27240 then checkRangeFast_sound ch2B_vst_chk_276 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_277 (by omega) (by omega)) else (if h : i < 27472 then checkRangeFast_sound ch2B_vst_chk_278 (by omega) (by omega) else (if h : i < 27583 then checkRangeFast_sound ch2B_vst_chk_279 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_280 (by omega) (by omega))))
        else
          if h : i < 39942 then
            if h : i < 34079 then
              if h : i < 31433 then
                if h : i < 29702 then
                  if h : i < 28620 then
                    (if h : i < 28144 then (if h : i < 27910 then (if h : i < 27794 then checkRangeFast_sound ch2B_vst_chk_281 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_282 (by omega) (by omega)) else (if h : i < 28033 then checkRangeFast_sound ch2B_vst_chk_283 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_284 (by omega) (by omega))) else (if h : i < 28400 then (if h : i < 28267 then checkRangeFast_sound ch2B_vst_chk_285 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_286 (by omega) (by omega)) else (if h : i < 28512 then checkRangeFast_sound ch2B_vst_chk_287 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_288 (by omega) (by omega))))
                  else
                    if h : i < 29110 then
                      (if h : i < 28875 then (if h : i < 28739 then checkRangeFast_sound ch2B_vst_chk_289 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_290 (by omega) (by omega)) else (if h : i < 29014 then checkRangeFast_sound ch2B_vst_chk_291 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_292 (by omega) (by omega)))
                    else
                      (if h : i < 29347 then (if h : i < 29218 then checkRangeFast_sound ch2B_vst_chk_293 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_294 (by omega) (by omega)) else (if h : i < 29473 then checkRangeFast_sound ch2B_vst_chk_295 (by omega) (by omega) else (if h : i < 29594 then checkRangeFast_sound ch2B_vst_chk_296 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_297 (by omega) (by omega))))
                else
                  if h : i < 30779 then
                    if h : i < 30178 then
                      (if h : i < 29956 then (if h : i < 29824 then checkRangeFast_sound ch2B_vst_chk_298 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_299 (by omega) (by omega)) else (if h : i < 30064 then checkRangeFast_sound ch2B_vst_chk_300 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_301 (by omega) (by omega)))
                    else
                      (if h : i < 30420 then (if h : i < 30297 then checkRangeFast_sound ch2B_vst_chk_302 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_303 (by omega) (by omega)) else (if h : i < 30534 then checkRangeFast_sound ch2B_vst_chk_304 (by omega) (by omega) else (if h : i < 30654 then checkRangeFast_sound ch2B_vst_chk_305 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_306 (by omega) (by omega))))
                  else
                    if h : i < 31118 then
                      (if h : i < 30955 then (if h : i < 30849 then checkRangeFast_sound ch2B_vst_chk_307 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_308 (by omega) (by omega)) else (if h : i < 31063 then checkRangeFast_sound ch2B_vst_chk_309 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_310 (by omega) (by omega)))
                    else
                      (if h : i < 31260 then (if h : i < 31178 then checkRangeFast_sound ch2B_vst_chk_311 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_312 (by omega) (by omega)) else (if h : i < 31360 then checkRangeFast_sound ch2B_vst_chk_313 (by omega) (by omega) else (if h : i < 31397 then checkRangeFast_sound ch2B_vst_chk_314 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_315 (by omega) (by omega))))
              else
                if h : i < 32724 then
                  if h : i < 32002 then
                    (if h : i < 31748 then (if h : i < 31602 then (if h : i < 31552 then checkRangeFast_sound ch2B_vst_chk_316 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_317 (by omega) (by omega)) else (if h : i < 31649 then checkRangeFast_sound ch2B_vst_chk_318 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_319 (by omega) (by omega))) else (if h : i < 31913 then (if h : i < 31863 then checkRangeFast_sound ch2B_vst_chk_320 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_321 (by omega) (by omega)) else (if h : i < 31961 then checkRangeFast_sound ch2B_vst_chk_322 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_323 (by omega) (by omega))))
                  else
                    if h : i < 32294 then
                      (if h : i < 32203 then (if h : i < 32128 then checkRangeFast_sound ch2B_vst_chk_324 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_325 (by omega) (by omega)) else (if h : i < 32255 then checkRangeFast_sound ch2B_vst_chk_326 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_327 (by omega) (by omega)))
                    else
                      (if h : i < 32486 then (if h : i < 32350 then checkRangeFast_sound ch2B_vst_chk_328 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_329 (by omega) (by omega)) else (if h : i < 32562 then checkRangeFast_sound ch2B_vst_chk_330 (by omega) (by omega) else (if h : i < 32652 then checkRangeFast_sound ch2B_vst_chk_331 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_332 (by omega) (by omega))))
                else
                  if h : i < 33344 then
                    if h : i < 33033 then
                      (if h : i < 32808 then (if h : i < 32773 then checkRangeFast_sound ch2B_vst_chk_333 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_334 (by omega) (by omega)) else (if h : i < 32926 then checkRangeFast_sound ch2B_vst_chk_335 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_336 (by omega) (by omega)))
                    else
                      (if h : i < 33205 then (if h : i < 33119 then checkRangeFast_sound ch2B_vst_chk_337 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_338 (by omega) (by omega)) else (if h : i < 33267 then checkRangeFast_sound ch2B_vst_chk_339 (by omega) (by omega) else (if h : i < 33324 then checkRangeFast_sound ch2B_vst_chk_340 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_341 (by omega) (by omega))))
                  else
                    if h : i < 33714 then
                      (if h : i < 33470 then (if h : i < 33391 then checkRangeFast_sound ch2B_vst_chk_342 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_343 (by omega) (by omega)) else (if h : i < 33600 then checkRangeFast_sound ch2B_vst_chk_344 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_345 (by omega) (by omega)))
                    else
                      (if h : i < 33917 then (if h : i < 33814 then checkRangeFast_sound ch2B_vst_chk_346 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_347 (by omega) (by omega)) else (if h : i < 33977 then checkRangeFast_sound ch2B_vst_chk_348 (by omega) (by omega) else (if h : i < 34025 then checkRangeFast_sound ch2B_vst_chk_349 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_350 (by omega) (by omega))))
            else
              if h : i < 36935 then
                if h : i < 35344 then
                  if h : i < 34839 then
                    (if h : i < 34354 then (if h : i < 34181 then (if h : i < 34132 then checkRangeFast_sound ch2B_vst_chk_351 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_352 (by omega) (by omega)) else (if h : i < 34238 then checkRangeFast_sound ch2B_vst_chk_353 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_354 (by omega) (by omega))) else (if h : i < 34616 then (if h : i < 34489 then checkRangeFast_sound ch2B_vst_chk_355 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_356 (by omega) (by omega)) else (if h : i < 34718 then checkRangeFast_sound ch2B_vst_chk_357 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_358 (by omega) (by omega))))
                  else
                    if h : i < 35137 then
                      (if h : i < 35037 then (if h : i < 34939 then checkRangeFast_sound ch2B_vst_chk_359 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_360 (by omega) (by omega)) else (if h : i < 35096 then checkRangeFast_sound ch2B_vst_chk_361 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_362 (by omega) (by omega)))
                    else
                      (if h : i < 35249 then (if h : i < 35203 then checkRangeFast_sound ch2B_vst_chk_363 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_364 (by omega) (by omega)) else (if h : i < 35266 then checkRangeFast_sound ch2B_vst_chk_365 (by omega) (by omega) else (if h : i < 35297 then checkRangeFast_sound ch2B_vst_chk_366 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_367 (by omega) (by omega))))
                else
                  if h : i < 36372 then
                    if h : i < 35849 then
                      (if h : i < 35609 then (if h : i < 35481 then checkRangeFast_sound ch2B_vst_chk_368 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_369 (by omega) (by omega)) else (if h : i < 35726 then checkRangeFast_sound ch2B_vst_chk_370 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_371 (by omega) (by omega)))
                    else
                      (if h : i < 36080 then (if h : i < 35957 then checkRangeFast_sound ch2B_vst_chk_372 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_373 (by omega) (by omega)) else (if h : i < 36166 then checkRangeFast_sound ch2B_vst_chk_374 (by omega) (by omega) else (if h : i < 36297 then checkRangeFast_sound ch2B_vst_chk_375 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_376 (by omega) (by omega))))
                  else
                    if h : i < 36660 then
                      (if h : i < 36502 then (if h : i < 36443 then checkRangeFast_sound ch2B_vst_chk_377 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_378 (by omega) (by omega)) else (if h : i < 36568 then checkRangeFast_sound ch2B_vst_chk_379 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_380 (by omega) (by omega)))
                    else
                      (if h : i < 36731 then (if h : i < 36703 then checkRangeFast_sound ch2B_vst_chk_381 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_382 (by omega) (by omega)) else (if h : i < 36761 then checkRangeFast_sound ch2B_vst_chk_383 (by omega) (by omega) else (if h : i < 36803 then checkRangeFast_sound ch2B_vst_chk_384 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_385 (by omega) (by omega))))
              else
                if h : i < 38306 then
                  if h : i < 37817 then
                    (if h : i < 37413 then (if h : i < 37192 then (if h : i < 37072 then checkRangeFast_sound ch2B_vst_chk_386 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_387 (by omega) (by omega)) else (if h : i < 37298 then checkRangeFast_sound ch2B_vst_chk_388 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_389 (by omega) (by omega))) else (if h : i < 37648 then (if h : i < 37532 then checkRangeFast_sound ch2B_vst_chk_390 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_391 (by omega) (by omega)) else (if h : i < 37749 then checkRangeFast_sound ch2B_vst_chk_392 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_393 (by omega) (by omega))))
                  else
                    if h : i < 38060 then
                      (if h : i < 37956 then (if h : i < 37884 then checkRangeFast_sound ch2B_vst_chk_394 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_395 (by omega) (by omega)) else (if h : i < 38010 then checkRangeFast_sound ch2B_vst_chk_396 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_397 (by omega) (by omega)))
                    else
                      (if h : i < 38175 then (if h : i < 38125 then checkRangeFast_sound ch2B_vst_chk_398 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_399 (by omega) (by omega)) else (if h : i < 38208 then checkRangeFast_sound ch2B_vst_chk_400 (by omega) (by omega) else (if h : i < 38246 then checkRangeFast_sound ch2B_vst_chk_401 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_402 (by omega) (by omega))))
                else
                  if h : i < 39316 then
                    if h : i < 38751 then
                      (if h : i < 38498 then (if h : i < 38368 then checkRangeFast_sound ch2B_vst_chk_403 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_404 (by omega) (by omega)) else (if h : i < 38621 then checkRangeFast_sound ch2B_vst_chk_405 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_406 (by omega) (by omega)))
                    else
                      (if h : i < 38996 then (if h : i < 38865 then checkRangeFast_sound ch2B_vst_chk_407 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_408 (by omega) (by omega)) else (if h : i < 39116 then checkRangeFast_sound ch2B_vst_chk_409 (by omega) (by omega) else (if h : i < 39197 then checkRangeFast_sound ch2B_vst_chk_410 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_411 (by omega) (by omega))))
                  else
                    if h : i < 39604 then
                      (if h : i < 39475 then (if h : i < 39403 then checkRangeFast_sound ch2B_vst_chk_412 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_413 (by omega) (by omega)) else (if h : i < 39553 then checkRangeFast_sound ch2B_vst_chk_414 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_415 (by omega) (by omega)))
                    else
                      (if h : i < 39744 then (if h : i < 39673 then checkRangeFast_sound ch2B_vst_chk_416 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_417 (by omega) (by omega)) else (if h : i < 39798 then checkRangeFast_sound ch2B_vst_chk_418 (by omega) (by omega) else (if h : i < 39870 then checkRangeFast_sound ch2B_vst_chk_419 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_420 (by omega) (by omega))))
          else
            if h : i < 47282 then
              if h : i < 43531 then
                if h : i < 41693 then
                  if h : i < 40676 then
                    (if h : i < 40144 then (if h : i < 40032 then (if h : i < 39986 then checkRangeFast_sound ch2B_vst_chk_421 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_422 (by omega) (by omega)) else (if h : i < 40084 then checkRangeFast_sound ch2B_vst_chk_423 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_424 (by omega) (by omega))) else (if h : i < 40403 then (if h : i < 40281 then checkRangeFast_sound ch2B_vst_chk_425 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_426 (by omega) (by omega)) else (if h : i < 40540 then checkRangeFast_sound ch2B_vst_chk_427 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_428 (by omega) (by omega))))
                  else
                    if h : i < 41201 then
                      (if h : i < 40955 then (if h : i < 40824 then checkRangeFast_sound ch2B_vst_chk_429 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_430 (by omega) (by omega)) else (if h : i < 41060 then checkRangeFast_sound ch2B_vst_chk_431 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_432 (by omega) (by omega)))
                    else
                      (if h : i < 41423 then (if h : i < 41325 then checkRangeFast_sound ch2B_vst_chk_433 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_434 (by omega) (by omega)) else (if h : i < 41509 then checkRangeFast_sound ch2B_vst_chk_435 (by omega) (by omega) else (if h : i < 41611 then checkRangeFast_sound ch2B_vst_chk_436 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_437 (by omega) (by omega))))
                else
                  if h : i < 42469 then
                    if h : i < 42000 then
                      (if h : i < 41864 then (if h : i < 41769 then checkRangeFast_sound ch2B_vst_chk_438 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_439 (by omega) (by omega)) else (if h : i < 41944 then checkRangeFast_sound ch2B_vst_chk_440 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_441 (by omega) (by omega)))
                    else
                      (if h : i < 42094 then (if h : i < 42039 then checkRangeFast_sound ch2B_vst_chk_442 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_443 (by omega) (by omega)) else (if h : i < 42222 then checkRangeFast_sound ch2B_vst_chk_444 (by omega) (by omega) else (if h : i < 42350 then checkRangeFast_sound ch2B_vst_chk_445 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_446 (by omega) (by omega))))
                  else
                    if h : i < 42947 then
                      (if h : i < 42727 then (if h : i < 42592 then checkRangeFast_sound ch2B_vst_chk_447 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_448 (by omega) (by omega)) else (if h : i < 42856 then checkRangeFast_sound ch2B_vst_chk_449 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_450 (by omega) (by omega)))
                    else
                      (if h : i < 43209 then (if h : i < 43078 then checkRangeFast_sound ch2B_vst_chk_451 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_452 (by omega) (by omega)) else (if h : i < 43323 then checkRangeFast_sound ch2B_vst_chk_453 (by omega) (by omega) else (if h : i < 43428 then checkRangeFast_sound ch2B_vst_chk_454 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_455 (by omega) (by omega))))
              else
                if h : i < 45389 then
                  if h : i < 44317 then
                    (if h : i < 43932 then (if h : i < 43720 then (if h : i < 43623 then checkRangeFast_sound ch2B_vst_chk_456 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_457 (by omega) (by omega)) else (if h : i < 43817 then checkRangeFast_sound ch2B_vst_chk_458 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_459 (by omega) (by omega))) else (if h : i < 44082 then (if h : i < 44034 then checkRangeFast_sound ch2B_vst_chk_460 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_461 (by omega) (by omega)) else (if h : i < 44193 then checkRangeFast_sound ch2B_vst_chk_462 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_463 (by omega) (by omega))))
                  else
                    if h : i < 44806 then
                      (if h : i < 44540 then (if h : i < 44436 then checkRangeFast_sound ch2B_vst_chk_464 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_465 (by omega) (by omega)) else (if h : i < 44682 then checkRangeFast_sound ch2B_vst_chk_466 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_467 (by omega) (by omega)))
                    else
                      (if h : i < 45031 then (if h : i < 44906 then checkRangeFast_sound ch2B_vst_chk_468 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_469 (by omega) (by omega)) else (if h : i < 45187 then checkRangeFast_sound ch2B_vst_chk_470 (by omega) (by omega) else (if h : i < 45286 then checkRangeFast_sound ch2B_vst_chk_471 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_472 (by omega) (by omega))))
                else
                  if h : i < 46204 then
                    if h : i < 45761 then
                      (if h : i < 45584 then (if h : i < 45493 then checkRangeFast_sound ch2B_vst_chk_473 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_474 (by omega) (by omega)) else (if h : i < 45674 then checkRangeFast_sound ch2B_vst_chk_475 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_476 (by omega) (by omega)))
                    else
                      (if h : i < 45975 then (if h : i < 45861 then checkRangeFast_sound ch2B_vst_chk_477 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_478 (by omega) (by omega)) else (if h : i < 46078 then checkRangeFast_sound ch2B_vst_chk_479 (by omega) (by omega) else (if h : i < 46148 then checkRangeFast_sound ch2B_vst_chk_480 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_481 (by omega) (by omega))))
                  else
                    if h : i < 46608 then
                      (if h : i < 46357 then (if h : i < 46251 then checkRangeFast_sound ch2B_vst_chk_482 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_483 (by omega) (by omega)) else (if h : i < 46488 then checkRangeFast_sound ch2B_vst_chk_484 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_485 (by omega) (by omega)))
                    else
                      (if h : i < 46855 then (if h : i < 46717 then checkRangeFast_sound ch2B_vst_chk_486 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_487 (by omega) (by omega)) else (if h : i < 46990 then checkRangeFast_sound ch2B_vst_chk_488 (by omega) (by omega) else (if h : i < 47132 then checkRangeFast_sound ch2B_vst_chk_489 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_490 (by omega) (by omega))))
            else
              if h : i < 51494 then
                if h : i < 49277 then
                  if h : i < 48253 then
                    (if h : i < 47764 then (if h : i < 47545 then (if h : i < 47424 then checkRangeFast_sound ch2B_vst_chk_491 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_492 (by omega) (by omega)) else (if h : i < 47653 then checkRangeFast_sound ch2B_vst_chk_493 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_494 (by omega) (by omega))) else (if h : i < 48010 then (if h : i < 47900 then checkRangeFast_sound ch2B_vst_chk_495 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_496 (by omega) (by omega)) else (if h : i < 48134 then checkRangeFast_sound ch2B_vst_chk_497 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_498 (by omega) (by omega))))
                  else
                    if h : i < 48616 then
                      (if h : i < 48469 then (if h : i < 48369 then checkRangeFast_sound ch2B_vst_chk_499 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_500 (by omega) (by omega)) else (if h : i < 48536 then checkRangeFast_sound ch2B_vst_chk_501 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_502 (by omega) (by omega)))
                    else
                      (if h : i < 48857 then (if h : i < 48723 then checkRangeFast_sound ch2B_vst_chk_503 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_504 (by omega) (by omega)) else (if h : i < 49008 then checkRangeFast_sound ch2B_vst_chk_505 (by omega) (by omega) else (if h : i < 49143 then checkRangeFast_sound ch2B_vst_chk_506 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_507 (by omega) (by omega))))
                else
                  if h : i < 50421 then
                    if h : i < 49795 then
                      (if h : i < 49525 then (if h : i < 49415 then checkRangeFast_sound ch2B_vst_chk_508 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_509 (by omega) (by omega)) else (if h : i < 49650 then checkRangeFast_sound ch2B_vst_chk_510 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_511 (by omega) (by omega)))
                    else
                      (if h : i < 50063 then (if h : i < 49926 then checkRangeFast_sound ch2B_vst_chk_512 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_513 (by omega) (by omega)) else (if h : i < 50203 then checkRangeFast_sound ch2B_vst_chk_514 (by omega) (by omega) else (if h : i < 50310 then checkRangeFast_sound ch2B_vst_chk_515 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_516 (by omega) (by omega))))
                  else
                    if h : i < 50791 then
                      (if h : i < 50600 then (if h : i < 50507 then checkRangeFast_sound ch2B_vst_chk_517 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_518 (by omega) (by omega)) else (if h : i < 50676 then checkRangeFast_sound ch2B_vst_chk_519 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_520 (by omega) (by omega)))
                    else
                      (if h : i < 51084 then (if h : i < 50940 then checkRangeFast_sound ch2B_vst_chk_521 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_522 (by omega) (by omega)) else (if h : i < 51229 then checkRangeFast_sound ch2B_vst_chk_523 (by omega) (by omega) else (if h : i < 51356 then checkRangeFast_sound ch2B_vst_chk_524 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_525 (by omega) (by omega))))
              else
                if h : i < 53682 then
                  if h : i < 52575 then
                    if h : i < 51975 then
                      (if h : i < 51730 then (if h : i < 51594 then checkRangeFast_sound ch2B_vst_chk_526 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_527 (by omega) (by omega)) else (if h : i < 51852 then checkRangeFast_sound ch2B_vst_chk_528 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_529 (by omega) (by omega)))
                    else
                      (if h : i < 52236 then (if h : i < 52128 then checkRangeFast_sound ch2B_vst_chk_530 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_531 (by omega) (by omega)) else (if h : i < 52356 then checkRangeFast_sound ch2B_vst_chk_532 (by omega) (by omega) else (if h : i < 52484 then checkRangeFast_sound ch2B_vst_chk_533 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_534 (by omega) (by omega))))
                  else
                    if h : i < 53018 then
                      (if h : i < 52780 then (if h : i < 52686 then checkRangeFast_sound ch2B_vst_chk_535 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_536 (by omega) (by omega)) else (if h : i < 52893 then checkRangeFast_sound ch2B_vst_chk_537 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_538 (by omega) (by omega)))
                    else
                      (if h : i < 53286 then (if h : i < 53143 then checkRangeFast_sound ch2B_vst_chk_539 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_540 (by omega) (by omega)) else (if h : i < 53420 then checkRangeFast_sound ch2B_vst_chk_541 (by omega) (by omega) else (if h : i < 53567 then checkRangeFast_sound ch2B_vst_chk_542 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_543 (by omega) (by omega))))
                else
                  if h : i < 54742 then
                    if h : i < 54167 then
                      (if h : i < 53942 then (if h : i < 53822 then checkRangeFast_sound ch2B_vst_chk_544 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_545 (by omega) (by omega)) else (if h : i < 54053 then checkRangeFast_sound ch2B_vst_chk_546 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_547 (by omega) (by omega)))
                    else
                      (if h : i < 54404 then (if h : i < 54298 then checkRangeFast_sound ch2B_vst_chk_548 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_549 (by omega) (by omega)) else (if h : i < 54502 then checkRangeFast_sound ch2B_vst_chk_550 (by omega) (by omega) else (if h : i < 54627 then checkRangeFast_sound ch2B_vst_chk_551 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_552 (by omega) (by omega))))
                  else
                    if h : i < 55235 then
                      (if h : i < 54992 then (if h : i < 54853 then checkRangeFast_sound ch2B_vst_chk_553 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_554 (by omega) (by omega)) else (if h : i < 55120 then checkRangeFast_sound ch2B_vst_chk_555 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_556 (by omega) (by omega)))
                    else
                      (if h : i < 55458 then (if h : i < 55327 then checkRangeFast_sound ch2B_vst_chk_557 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_558 (by omega) (by omega)) else (if h : i < 55584 then checkRangeFast_sound ch2B_vst_chk_559 (by omega) (by omega) else (if h : i < 55694 then checkRangeFast_sound ch2B_vst_chk_560 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_561 (by omega) (by omega))))

private theorem ch2B_vst_all_1 : ∀ i, 55834 ≤ i → i < 102859 → (checkVStepAt ch2B_Ns ch2B_Nrcp ch2B_vecs ch2B_stepTbl ch2B_vStep) i = true := fun i hlo hi =>
        if h : i < 77914 then
          if h : i < 67513 then
            if h : i < 64264 then
              if h : i < 60060 then
                if h : i < 57823 then
                  if h : i < 56786 then
                    (if h : i < 56269 then (if h : i < 56067 then (if h : i < 55972 then checkRangeFast_sound ch2B_vst_chk_562 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_563 (by omega) (by omega)) else (if h : i < 56187 then checkRangeFast_sound ch2B_vst_chk_564 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_565 (by omega) (by omega))) else (if h : i < 56522 then (if h : i < 56399 then checkRangeFast_sound ch2B_vst_chk_566 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_567 (by omega) (by omega)) else (if h : i < 56652 then checkRangeFast_sound ch2B_vst_chk_568 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_569 (by omega) (by omega))))
                  else
                    if h : i < 57300 then
                      (if h : i < 57052 then (if h : i < 56920 then checkRangeFast_sound ch2B_vst_chk_570 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_571 (by omega) (by omega)) else (if h : i < 57191 then checkRangeFast_sound ch2B_vst_chk_572 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_573 (by omega) (by omega)))
                    else
                      (if h : i < 57514 then (if h : i < 57415 then checkRangeFast_sound ch2B_vst_chk_574 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_575 (by omega) (by omega)) else (if h : i < 57619 then checkRangeFast_sound ch2B_vst_chk_576 (by omega) (by omega) else (if h : i < 57749 then checkRangeFast_sound ch2B_vst_chk_577 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_578 (by omega) (by omega))))
                else
                  if h : i < 58958 then
                    if h : i < 58319 then
                      (if h : i < 58085 then (if h : i < 57958 then checkRangeFast_sound ch2B_vst_chk_579 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_580 (by omega) (by omega)) else (if h : i < 58207 then checkRangeFast_sound ch2B_vst_chk_581 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_582 (by omega) (by omega)))
                    else
                      (if h : i < 58567 then (if h : i < 58422 then checkRangeFast_sound ch2B_vst_chk_583 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_584 (by omega) (by omega)) else (if h : i < 58712 then checkRangeFast_sound ch2B_vst_chk_585 (by omega) (by omega) else (if h : i < 58820 then checkRangeFast_sound ch2B_vst_chk_586 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_587 (by omega) (by omega))))
                  else
                    if h : i < 59448 then
                      (if h : i < 59213 then (if h : i < 59090 then checkRangeFast_sound ch2B_vst_chk_588 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_589 (by omega) (by omega)) else (if h : i < 59345 then checkRangeFast_sound ch2B_vst_chk_590 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_591 (by omega) (by omega)))
                    else
                      (if h : i < 59701 then (if h : i < 59581 then checkRangeFast_sound ch2B_vst_chk_592 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_593 (by omega) (by omega)) else (if h : i < 59841 then checkRangeFast_sound ch2B_vst_chk_594 (by omega) (by omega) else (if h : i < 59970 then checkRangeFast_sound ch2B_vst_chk_595 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_596 (by omega) (by omega))))
              else
                if h : i < 62152 then
                  if h : i < 61072 then
                    (if h : i < 60554 then (if h : i < 60309 then (if h : i < 60209 then checkRangeFast_sound ch2B_vst_chk_597 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_598 (by omega) (by omega)) else (if h : i < 60435 then checkRangeFast_sound ch2B_vst_chk_599 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_600 (by omega) (by omega))) else (if h : i < 60816 then (if h : i < 60679 then checkRangeFast_sound ch2B_vst_chk_601 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_602 (by omega) (by omega)) else (if h : i < 60932 then checkRangeFast_sound ch2B_vst_chk_603 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_604 (by omega) (by omega))))
                  else
                    if h : i < 61538 then
                      (if h : i < 61346 then (if h : i < 61211 then checkRangeFast_sound ch2B_vst_chk_605 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_606 (by omega) (by omega)) else (if h : i < 61438 then checkRangeFast_sound ch2B_vst_chk_607 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_608 (by omega) (by omega)))
                    else
                      (if h : i < 61774 then (if h : i < 61663 then checkRangeFast_sound ch2B_vst_chk_609 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_610 (by omega) (by omega)) else (if h : i < 61910 then checkRangeFast_sound ch2B_vst_chk_611 (by omega) (by omega) else (if h : i < 62015 then checkRangeFast_sound ch2B_vst_chk_612 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_613 (by omega) (by omega))))
                else
                  if h : i < 63283 then
                    if h : i < 62630 then
                      (if h : i < 62383 then (if h : i < 62273 then checkRangeFast_sound ch2B_vst_chk_614 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_615 (by omega) (by omega)) else (if h : i < 62499 then checkRangeFast_sound ch2B_vst_chk_616 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_617 (by omega) (by omega)))
                    else
                      (if h : i < 62916 then (if h : i < 62771 then checkRangeFast_sound ch2B_vst_chk_618 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_619 (by omega) (by omega)) else (if h : i < 63048 then checkRangeFast_sound ch2B_vst_chk_620 (by omega) (by omega) else (if h : i < 63168 then checkRangeFast_sound ch2B_vst_chk_621 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_622 (by omega) (by omega))))
                  else
                    if h : i < 63702 then
                      (if h : i < 63521 then (if h : i < 63406 then checkRangeFast_sound ch2B_vst_chk_623 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_624 (by omega) (by omega)) else (if h : i < 63638 then checkRangeFast_sound ch2B_vst_chk_625 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_626 (by omega) (by omega)))
                    else
                      (if h : i < 63958 then (if h : i < 63813 then checkRangeFast_sound ch2B_vst_chk_627 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_628 (by omega) (by omega)) else (if h : i < 64043 then checkRangeFast_sound ch2B_vst_chk_629 (by omega) (by omega) else (if h : i < 64144 then checkRangeFast_sound ch2B_vst_chk_630 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_631 (by omega) (by omega))))
            else
              if h : i < 65709 then
                if h : i < 65028 then
                  if h : i < 64706 then
                    (if h : i < 64573 then (if h : i < 64458 then (if h : i < 64372 then checkRangeFast_sound ch2B_vst_chk_632 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_633 (by omega) (by omega)) else (if h : i < 64544 then checkRangeFast_sound ch2B_vst_chk_634 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_635 (by omega) (by omega))) else (if h : i < 64651 then (if h : i < 64598 then checkRangeFast_sound ch2B_vst_chk_636 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_637 (by omega) (by omega)) else (if h : i < 64674 then checkRangeFast_sound ch2B_vst_chk_638 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_639 (by omega) (by omega))))
                  else
                    if h : i < 64859 then
                      (if h : i < 64776 then (if h : i < 64735 then checkRangeFast_sound ch2B_vst_chk_640 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_641 (by omega) (by omega)) else (if h : i < 64825 then checkRangeFast_sound ch2B_vst_chk_642 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_643 (by omega) (by omega)))
                    else
                      (if h : i < 64933 then (if h : i < 64894 then checkRangeFast_sound ch2B_vst_chk_644 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_645 (by omega) (by omega)) else (if h : i < 64964 then checkRangeFast_sound ch2B_vst_chk_646 (by omega) (by omega) else (if h : i < 64994 then checkRangeFast_sound ch2B_vst_chk_647 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_648 (by omega) (by omega))))
                else
                  if h : i < 65349 then
                    if h : i < 65179 then
                      (if h : i < 65118 then (if h : i < 65066 then checkRangeFast_sound ch2B_vst_chk_649 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_650 (by omega) (by omega)) else (if h : i < 65157 then checkRangeFast_sound ch2B_vst_chk_651 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_652 (by omega) (by omega)))
                    else
                      (if h : i < 65252 then (if h : i < 65213 then checkRangeFast_sound ch2B_vst_chk_653 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_654 (by omega) (by omega)) else (if h : i < 65281 then checkRangeFast_sound ch2B_vst_chk_655 (by omega) (by omega) else (if h : i < 65321 then checkRangeFast_sound ch2B_vst_chk_656 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_657 (by omega) (by omega))))
                  else
                    if h : i < 65505 then
                      (if h : i < 65421 then (if h : i < 65393 then checkRangeFast_sound ch2B_vst_chk_658 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_659 (by omega) (by omega)) else (if h : i < 65468 then checkRangeFast_sound ch2B_vst_chk_660 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_661 (by omega) (by omega)))
                    else
                      (if h : i < 65587 then (if h : i < 65553 then checkRangeFast_sound ch2B_vst_chk_662 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_663 (by omega) (by omega)) else (if h : i < 65626 then checkRangeFast_sound ch2B_vst_chk_664 (by omega) (by omega) else (if h : i < 65672 then checkRangeFast_sound ch2B_vst_chk_665 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_666 (by omega) (by omega))))
              else
                if h : i < 66520 then
                  if h : i < 66085 then
                    (if h : i < 65900 then (if h : i < 65807 then (if h : i < 65765 then checkRangeFast_sound ch2B_vst_chk_667 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_668 (by omega) (by omega)) else (if h : i < 65835 then checkRangeFast_sound ch2B_vst_chk_669 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_670 (by omega) (by omega))) else (if h : i < 65991 then (if h : i < 65947 then checkRangeFast_sound ch2B_vst_chk_671 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_672 (by omega) (by omega)) else (if h : i < 66028 then checkRangeFast_sound ch2B_vst_chk_673 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_674 (by omega) (by omega))))
                  else
                    if h : i < 66311 then
                      (if h : i < 66200 then (if h : i < 66145 then checkRangeFast_sound ch2B_vst_chk_675 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_676 (by omega) (by omega)) else (if h : i < 66267 then checkRangeFast_sound ch2B_vst_chk_677 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_678 (by omega) (by omega)))
                    else
                      (if h : i < 66406 then (if h : i < 66376 then checkRangeFast_sound ch2B_vst_chk_679 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_680 (by omega) (by omega)) else (if h : i < 66445 then checkRangeFast_sound ch2B_vst_chk_681 (by omega) (by omega) else (if h : i < 66485 then checkRangeFast_sound ch2B_vst_chk_682 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_683 (by omega) (by omega))))
                else
                  if h : i < 67020 then
                    if h : i < 66748 then
                      (if h : i < 66648 then (if h : i < 66592 then checkRangeFast_sound ch2B_vst_chk_684 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_685 (by omega) (by omega)) else (if h : i < 66695 then checkRangeFast_sound ch2B_vst_chk_686 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_687 (by omega) (by omega)))
                    else
                      (if h : i < 66839 then (if h : i < 66802 then checkRangeFast_sound ch2B_vst_chk_688 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_689 (by omega) (by omega)) else (if h : i < 66892 then checkRangeFast_sound ch2B_vst_chk_690 (by omega) (by omega) else (if h : i < 66952 then checkRangeFast_sound ch2B_vst_chk_691 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_692 (by omega) (by omega))))
                  else
                    if h : i < 67180 then
                      (if h : i < 67109 then (if h : i < 67059 then checkRangeFast_sound ch2B_vst_chk_693 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_694 (by omega) (by omega)) else (if h : i < 67152 then checkRangeFast_sound ch2B_vst_chk_695 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_696 (by omega) (by omega)))
                    else
                      (if h : i < 67298 then (if h : i < 67231 then checkRangeFast_sound ch2B_vst_chk_697 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_698 (by omega) (by omega)) else (if h : i < 67354 then checkRangeFast_sound ch2B_vst_chk_699 (by omega) (by omega) else (if h : i < 67443 then checkRangeFast_sound ch2B_vst_chk_700 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_701 (by omega) (by omega))))
          else
            if h : i < 72225 then
              if h : i < 69766 then
                if h : i < 68620 then
                  if h : i < 67995 then
                    (if h : i < 67756 then (if h : i < 67638 then (if h : i < 67585 then checkRangeFast_sound ch2B_vst_chk_702 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_703 (by omega) (by omega)) else (if h : i < 67694 then checkRangeFast_sound ch2B_vst_chk_704 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_705 (by omega) (by omega))) else (if h : i < 67910 then (if h : i < 67832 then checkRangeFast_sound ch2B_vst_chk_706 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_707 (by omega) (by omega)) else (if h : i < 67953 then checkRangeFast_sound ch2B_vst_chk_708 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_709 (by omega) (by omega))))
                  else
                    if h : i < 68270 then
                      (if h : i < 68158 then (if h : i < 68079 then checkRangeFast_sound ch2B_vst_chk_710 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_711 (by omega) (by omega)) else (if h : i < 68225 then checkRangeFast_sound ch2B_vst_chk_712 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_713 (by omega) (by omega)))
                    else
                      (if h : i < 68407 then (if h : i < 68330 then checkRangeFast_sound ch2B_vst_chk_714 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_715 (by omega) (by omega)) else (if h : i < 68478 then checkRangeFast_sound ch2B_vst_chk_716 (by omega) (by omega) else (if h : i < 68554 then checkRangeFast_sound ch2B_vst_chk_717 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_718 (by omega) (by omega))))
                else
                  if h : i < 69169 then
                    if h : i < 68906 then
                      (if h : i < 68754 then (if h : i < 68693 then checkRangeFast_sound ch2B_vst_chk_719 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_720 (by omega) (by omega)) else (if h : i < 68821 then checkRangeFast_sound ch2B_vst_chk_721 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_722 (by omega) (by omega)))
                    else
                      (if h : i < 69018 then (if h : i < 68961 then checkRangeFast_sound ch2B_vst_chk_723 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_724 (by omega) (by omega)) else (if h : i < 69041 then checkRangeFast_sound ch2B_vst_chk_725 (by omega) (by omega) else (if h : i < 69091 then checkRangeFast_sound ch2B_vst_chk_726 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_727 (by omega) (by omega))))
                  else
                    if h : i < 69409 then
                      (if h : i < 69294 then (if h : i < 69259 then checkRangeFast_sound ch2B_vst_chk_728 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_729 (by omega) (by omega)) else (if h : i < 69333 then checkRangeFast_sound ch2B_vst_chk_730 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_731 (by omega) (by omega)))
                    else
                      (if h : i < 69561 then (if h : i < 69481 then checkRangeFast_sound ch2B_vst_chk_732 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_733 (by omega) (by omega)) else (if h : i < 69637 then checkRangeFast_sound ch2B_vst_chk_734 (by omega) (by omega) else (if h : i < 69699 then checkRangeFast_sound ch2B_vst_chk_735 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_736 (by omega) (by omega))))
              else
                if h : i < 70845 then
                  if h : i < 70330 then
                    (if h : i < 70045 then (if h : i < 69898 then (if h : i < 69846 then checkRangeFast_sound ch2B_vst_chk_737 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_738 (by omega) (by omega)) else (if h : i < 69975 then checkRangeFast_sound ch2B_vst_chk_739 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_740 (by omega) (by omega))) else (if h : i < 70211 then (if h : i < 70141 then checkRangeFast_sound ch2B_vst_chk_741 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_742 (by omega) (by omega)) else (if h : i < 70267 then checkRangeFast_sound ch2B_vst_chk_743 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_744 (by omega) (by omega))))
                  else
                    if h : i < 70603 then
                      (if h : i < 70477 then (if h : i < 70392 then checkRangeFast_sound ch2B_vst_chk_745 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_746 (by omega) (by omega)) else (if h : i < 70536 then checkRangeFast_sound ch2B_vst_chk_747 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_748 (by omega) (by omega)))
                    else
                      (if h : i < 70706 then (if h : i < 70657 then checkRangeFast_sound ch2B_vst_chk_749 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_750 (by omega) (by omega)) else (if h : i < 70767 then checkRangeFast_sound ch2B_vst_chk_751 (by omega) (by omega) else (if h : i < 70817 then checkRangeFast_sound ch2B_vst_chk_752 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_753 (by omega) (by omega))))
                else
                  if h : i < 71549 then
                    if h : i < 71136 then
                      (if h : i < 70972 then (if h : i < 70915 then checkRangeFast_sound ch2B_vst_chk_754 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_755 (by omega) (by omega)) else (if h : i < 71048 then checkRangeFast_sound ch2B_vst_chk_756 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_757 (by omega) (by omega)))
                    else
                      (if h : i < 71310 then (if h : i < 71218 then checkRangeFast_sound ch2B_vst_chk_758 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_759 (by omega) (by omega)) else (if h : i < 71378 then checkRangeFast_sound ch2B_vst_chk_760 (by omega) (by omega) else (if h : i < 71466 then checkRangeFast_sound ch2B_vst_chk_761 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_762 (by omega) (by omega))))
                  else
                    if h : i < 71831 then
                      (if h : i < 71698 then (if h : i < 71631 then checkRangeFast_sound ch2B_vst_chk_763 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_764 (by omega) (by omega)) else (if h : i < 71768 then checkRangeFast_sound ch2B_vst_chk_765 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_766 (by omega) (by omega)))
                    else
                      (if h : i < 72019 then (if h : i < 71930 then checkRangeFast_sound ch2B_vst_chk_767 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_768 (by omega) (by omega)) else (if h : i < 72100 then checkRangeFast_sound ch2B_vst_chk_769 (by omega) (by omega) else (if h : i < 72167 then checkRangeFast_sound ch2B_vst_chk_770 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_771 (by omega) (by omega))))
            else
              if h : i < 74891 then
                if h : i < 73460 then
                  if h : i < 72708 then
                    (if h : i < 72434 then (if h : i < 72314 then (if h : i < 72287 then checkRangeFast_sound ch2B_vst_chk_772 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_773 (by omega) (by omega)) else (if h : i < 72372 then checkRangeFast_sound ch2B_vst_chk_774 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_775 (by omega) (by omega))) else (if h : i < 72540 then (if h : i < 72500 then checkRangeFast_sound ch2B_vst_chk_776 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_777 (by omega) (by omega)) else (if h : i < 72618 then checkRangeFast_sound ch2B_vst_chk_778 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_779 (by omega) (by omega))))
                  else
                    if h : i < 73043 then
                      (if h : i < 72885 then (if h : i < 72794 then checkRangeFast_sound ch2B_vst_chk_780 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_781 (by omega) (by omega)) else (if h : i < 72966 then checkRangeFast_sound ch2B_vst_chk_782 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_783 (by omega) (by omega)))
                    else
                      (if h : i < 73204 then (if h : i < 73121 then checkRangeFast_sound ch2B_vst_chk_784 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_785 (by omega) (by omega)) else (if h : i < 73297 then checkRangeFast_sound ch2B_vst_chk_786 (by omega) (by omega) else (if h : i < 73362 then checkRangeFast_sound ch2B_vst_chk_787 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_788 (by omega) (by omega))))
                else
                  if h : i < 74213 then
                    if h : i < 73771 then
                      (if h : i < 73578 then (if h : i < 73517 then checkRangeFast_sound ch2B_vst_chk_789 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_790 (by omega) (by omega)) else (if h : i < 73672 then checkRangeFast_sound ch2B_vst_chk_791 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_792 (by omega) (by omega)))
                    else
                      (if h : i < 73967 then (if h : i < 73880 then checkRangeFast_sound ch2B_vst_chk_793 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_794 (by omega) (by omega)) else (if h : i < 74058 then checkRangeFast_sound ch2B_vst_chk_795 (by omega) (by omega) else (if h : i < 74131 then checkRangeFast_sound ch2B_vst_chk_796 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_797 (by omega) (by omega))))
                  else
                    if h : i < 74455 then
                      (if h : i < 74317 then (if h : i < 74263 then checkRangeFast_sound ch2B_vst_chk_798 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_799 (by omega) (by omega)) else (if h : i < 74385 then checkRangeFast_sound ch2B_vst_chk_800 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_801 (by omega) (by omega)))
                    else
                      (if h : i < 74623 then (if h : i < 74534 then checkRangeFast_sound ch2B_vst_chk_802 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_803 (by omega) (by omega)) else (if h : i < 74701 then checkRangeFast_sound ch2B_vst_chk_804 (by omega) (by omega) else (if h : i < 74778 then checkRangeFast_sound ch2B_vst_chk_805 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_806 (by omega) (by omega))))
              else
                if h : i < 76440 then
                  if h : i < 75657 then
                    if h : i < 75253 then
                      (if h : i < 75072 then (if h : i < 74981 then checkRangeFast_sound ch2B_vst_chk_807 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_808 (by omega) (by omega)) else (if h : i < 75155 then checkRangeFast_sound ch2B_vst_chk_809 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_810 (by omega) (by omega)))
                    else
                      (if h : i < 75403 then (if h : i < 75337 then checkRangeFast_sound ch2B_vst_chk_811 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_812 (by omega) (by omega)) else (if h : i < 75491 then checkRangeFast_sound ch2B_vst_chk_813 (by omega) (by omega) else (if h : i < 75572 then checkRangeFast_sound ch2B_vst_chk_814 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_815 (by omega) (by omega))))
                  else
                    if h : i < 75999 then
                      (if h : i < 75837 then (if h : i < 75747 then checkRangeFast_sound ch2B_vst_chk_816 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_817 (by omega) (by omega)) else (if h : i < 75901 then checkRangeFast_sound ch2B_vst_chk_818 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_819 (by omega) (by omega)))
                    else
                      (if h : i < 76179 then (if h : i < 76090 then checkRangeFast_sound ch2B_vst_chk_820 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_821 (by omega) (by omega)) else (if h : i < 76266 then checkRangeFast_sound ch2B_vst_chk_822 (by omega) (by omega) else (if h : i < 76348 then checkRangeFast_sound ch2B_vst_chk_823 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_824 (by omega) (by omega))))
                else
                  if h : i < 77117 then
                    if h : i < 76731 then
                      (if h : i < 76575 then (if h : i < 76517 then checkRangeFast_sound ch2B_vst_chk_825 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_826 (by omega) (by omega)) else (if h : i < 76655 then checkRangeFast_sound ch2B_vst_chk_827 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_828 (by omega) (by omega)))
                    else
                      (if h : i < 76843 then (if h : i < 76792 then checkRangeFast_sound ch2B_vst_chk_829 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_830 (by omega) (by omega)) else (if h : i < 76953 then checkRangeFast_sound ch2B_vst_chk_831 (by omega) (by omega) else (if h : i < 77026 then checkRangeFast_sound ch2B_vst_chk_832 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_833 (by omega) (by omega))))
                  else
                    if h : i < 77478 then
                      (if h : i < 77292 then (if h : i < 77199 then checkRangeFast_sound ch2B_vst_chk_834 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_835 (by omega) (by omega)) else (if h : i < 77389 then checkRangeFast_sound ch2B_vst_chk_836 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_837 (by omega) (by omega)))
                    else
                      (if h : i < 77657 then (if h : i < 77567 then checkRangeFast_sound ch2B_vst_chk_838 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_839 (by omega) (by omega)) else (if h : i < 77734 then checkRangeFast_sound ch2B_vst_chk_840 (by omega) (by omega) else (if h : i < 77809 then checkRangeFast_sound ch2B_vst_chk_841 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_842 (by omega) (by omega))))
        else
          if h : i < 90441 then
            if h : i < 84299 then
              if h : i < 81070 then
                if h : i < 79426 then
                  if h : i < 78692 then
                    (if h : i < 78291 then (if h : i < 78095 then (if h : i < 78002 then checkRangeFast_sound ch2B_vst_chk_843 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_844 (by omega) (by omega)) else (if h : i < 78184 then checkRangeFast_sound ch2B_vst_chk_845 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_846 (by omega) (by omega))) else (if h : i < 78493 then (if h : i < 78404 then checkRangeFast_sound ch2B_vst_chk_847 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_848 (by omega) (by omega)) else (if h : i < 78590 then checkRangeFast_sound ch2B_vst_chk_849 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_850 (by omega) (by omega))))
                  else
                    if h : i < 79052 then
                      (if h : i < 78890 then (if h : i < 78780 then checkRangeFast_sound ch2B_vst_chk_851 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_852 (by omega) (by omega)) else (if h : i < 78965 then checkRangeFast_sound ch2B_vst_chk_853 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_854 (by omega) (by omega)))
                    else
                      (if h : i < 79209 then (if h : i < 79156 then checkRangeFast_sound ch2B_vst_chk_855 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_856 (by omega) (by omega)) else (if h : i < 79256 then checkRangeFast_sound ch2B_vst_chk_857 (by omega) (by omega) else (if h : i < 79343 then checkRangeFast_sound ch2B_vst_chk_858 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_859 (by omega) (by omega))))
                else
                  if h : i < 80236 then
                    if h : i < 79798 then
                      (if h : i < 79582 then (if h : i < 79499 then checkRangeFast_sound ch2B_vst_chk_860 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_861 (by omega) (by omega)) else (if h : i < 79680 then checkRangeFast_sound ch2B_vst_chk_862 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_863 (by omega) (by omega)))
                    else
                      (if h : i < 79984 then (if h : i < 79907 then checkRangeFast_sound ch2B_vst_chk_864 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_865 (by omega) (by omega)) else (if h : i < 80074 then checkRangeFast_sound ch2B_vst_chk_866 (by omega) (by omega) else (if h : i < 80152 then checkRangeFast_sound ch2B_vst_chk_867 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_868 (by omega) (by omega))))
                  else
                    if h : i < 80626 then
                      (if h : i < 80445 then (if h : i < 80342 then checkRangeFast_sound ch2B_vst_chk_869 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_870 (by omega) (by omega)) else (if h : i < 80526 then checkRangeFast_sound ch2B_vst_chk_871 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_872 (by omega) (by omega)))
                    else
                      (if h : i < 80801 then (if h : i < 80721 then checkRangeFast_sound ch2B_vst_chk_873 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_874 (by omega) (by omega)) else (if h : i < 80892 then checkRangeFast_sound ch2B_vst_chk_875 (by omega) (by omega) else (if h : i < 80965 then checkRangeFast_sound ch2B_vst_chk_876 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_877 (by omega) (by omega))))
              else
                if h : i < 82510 then
                  if h : i < 81750 then
                    (if h : i < 81487 then (if h : i < 81265 then (if h : i < 81161 then checkRangeFast_sound ch2B_vst_chk_878 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_879 (by omega) (by omega)) else (if h : i < 81381 then checkRangeFast_sound ch2B_vst_chk_880 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_881 (by omega) (by omega))) else (if h : i < 81636 then (if h : i < 81557 then checkRangeFast_sound ch2B_vst_chk_882 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_883 (by omega) (by omega)) else (if h : i < 81699 then checkRangeFast_sound ch2B_vst_chk_884 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_885 (by omega) (by omega))))
                  else
                    if h : i < 82110 then
                      (if h : i < 81922 then (if h : i < 81836 then checkRangeFast_sound ch2B_vst_chk_886 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_887 (by omega) (by omega)) else (if h : i < 82021 then checkRangeFast_sound ch2B_vst_chk_888 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_889 (by omega) (by omega)))
                    else
                      (if h : i < 82304 then (if h : i < 82209 then checkRangeFast_sound ch2B_vst_chk_890 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_891 (by omega) (by omega)) else (if h : i < 82386 then checkRangeFast_sound ch2B_vst_chk_892 (by omega) (by omega) else (if h : i < 82449 then checkRangeFast_sound ch2B_vst_chk_893 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_894 (by omega) (by omega))))
                else
                  if h : i < 83381 then
                    if h : i < 82905 then
                      (if h : i < 82689 then (if h : i < 82598 then checkRangeFast_sound ch2B_vst_chk_895 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_896 (by omega) (by omega)) else (if h : i < 82794 then checkRangeFast_sound ch2B_vst_chk_897 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_898 (by omega) (by omega)))
                    else
                      (if h : i < 83083 then (if h : i < 83003 then checkRangeFast_sound ch2B_vst_chk_899 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_900 (by omega) (by omega)) else (if h : i < 83184 then checkRangeFast_sound ch2B_vst_chk_901 (by omega) (by omega) else (if h : i < 83279 then checkRangeFast_sound ch2B_vst_chk_902 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_903 (by omega) (by omega))))
                  else
                    if h : i < 83852 then
                      (if h : i < 83609 then (if h : i < 83497 then checkRangeFast_sound ch2B_vst_chk_904 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_905 (by omega) (by omega)) else (if h : i < 83743 then checkRangeFast_sound ch2B_vst_chk_906 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_907 (by omega) (by omega)))
                    else
                      (if h : i < 84034 then (if h : i < 83942 then checkRangeFast_sound ch2B_vst_chk_908 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_909 (by omega) (by omega)) else (if h : i < 84119 then checkRangeFast_sound ch2B_vst_chk_910 (by omega) (by omega) else (if h : i < 84211 then checkRangeFast_sound ch2B_vst_chk_911 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_912 (by omega) (by omega))))
            else
              if h : i < 87333 then
                if h : i < 85795 then
                  if h : i < 84978 then
                    (if h : i < 84669 then (if h : i < 84498 then (if h : i < 84398 then checkRangeFast_sound ch2B_vst_chk_913 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_914 (by omega) (by omega)) else (if h : i < 84614 then checkRangeFast_sound ch2B_vst_chk_915 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_916 (by omega) (by omega))) else (if h : i < 84799 then (if h : i < 84721 then checkRangeFast_sound ch2B_vst_chk_917 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_918 (by omega) (by omega)) else (if h : i < 84885 then checkRangeFast_sound ch2B_vst_chk_919 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_920 (by omega) (by omega))))
                  else
                    if h : i < 85313 then
                      (if h : i < 85169 then (if h : i < 85066 then checkRangeFast_sound ch2B_vst_chk_921 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_922 (by omega) (by omega)) else (if h : i < 85250 then checkRangeFast_sound ch2B_vst_chk_923 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_924 (by omega) (by omega)))
                    else
                      (if h : i < 85460 then (if h : i < 85368 then checkRangeFast_sound ch2B_vst_chk_925 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_926 (by omega) (by omega)) else (if h : i < 85579 then checkRangeFast_sound ch2B_vst_chk_927 (by omega) (by omega) else (if h : i < 85681 then checkRangeFast_sound ch2B_vst_chk_928 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_929 (by omega) (by omega))))
                else
                  if h : i < 86643 then
                    if h : i < 86162 then
                      (if h : i < 85967 then (if h : i < 85880 then checkRangeFast_sound ch2B_vst_chk_930 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_931 (by omega) (by omega)) else (if h : i < 86081 then checkRangeFast_sound ch2B_vst_chk_932 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_933 (by omega) (by omega)))
                    else
                      (if h : i < 86351 then (if h : i < 86246 then checkRangeFast_sound ch2B_vst_chk_934 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_935 (by omega) (by omega)) else (if h : i < 86438 then checkRangeFast_sound ch2B_vst_chk_936 (by omega) (by omega) else (if h : i < 86521 then checkRangeFast_sound ch2B_vst_chk_937 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_938 (by omega) (by omega))))
                  else
                    if h : i < 86918 then
                      (if h : i < 86788 then (if h : i < 86731 then checkRangeFast_sound ch2B_vst_chk_939 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_940 (by omega) (by omega)) else (if h : i < 86863 then checkRangeFast_sound ch2B_vst_chk_941 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_942 (by omega) (by omega)))
                    else
                      (if h : i < 87051 then (if h : i < 86969 then checkRangeFast_sound ch2B_vst_chk_943 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_944 (by omega) (by omega)) else (if h : i < 87169 then checkRangeFast_sound ch2B_vst_chk_945 (by omega) (by omega) else (if h : i < 87252 then checkRangeFast_sound ch2B_vst_chk_946 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_947 (by omega) (by omega))))
              else
                if h : i < 88800 then
                  if h : i < 88066 then
                    (if h : i < 87684 then (if h : i < 87500 then (if h : i < 87426 then checkRangeFast_sound ch2B_vst_chk_948 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_949 (by omega) (by omega)) else (if h : i < 87596 then checkRangeFast_sound ch2B_vst_chk_950 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_951 (by omega) (by omega))) else (if h : i < 87900 then (if h : i < 87788 then checkRangeFast_sound ch2B_vst_chk_952 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_953 (by omega) (by omega)) else (if h : i < 87980 then checkRangeFast_sound ch2B_vst_chk_954 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_955 (by omega) (by omega))))
                  else
                    if h : i < 88455 then
                      (if h : i < 88259 then (if h : i < 88148 then checkRangeFast_sound ch2B_vst_chk_956 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_957 (by omega) (by omega)) else (if h : i < 88346 then checkRangeFast_sound ch2B_vst_chk_958 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_959 (by omega) (by omega)))
                    else
                      (if h : i < 88614 then (if h : i < 88514 then checkRangeFast_sound ch2B_vst_chk_960 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_961 (by omega) (by omega)) else (if h : i < 88707 then checkRangeFast_sound ch2B_vst_chk_962 (by omega) (by omega) else (if h : i < 88758 then checkRangeFast_sound ch2B_vst_chk_963 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_964 (by omega) (by omega))))
                else
                  if h : i < 89609 then
                    if h : i < 89169 then
                      (if h : i < 88991 then (if h : i < 88902 then checkRangeFast_sound ch2B_vst_chk_965 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_966 (by omega) (by omega)) else (if h : i < 89081 then checkRangeFast_sound ch2B_vst_chk_967 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_968 (by omega) (by omega)))
                    else
                      (if h : i < 89343 then (if h : i < 89256 then checkRangeFast_sound ch2B_vst_chk_969 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_970 (by omega) (by omega)) else (if h : i < 89406 then checkRangeFast_sound ch2B_vst_chk_971 (by omega) (by omega) else (if h : i < 89509 then checkRangeFast_sound ch2B_vst_chk_972 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_973 (by omega) (by omega))))
                  else
                    if h : i < 89969 then
                      (if h : i < 89797 then (if h : i < 89720 then checkRangeFast_sound ch2B_vst_chk_974 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_975 (by omega) (by omega)) else (if h : i < 89903 then checkRangeFast_sound ch2B_vst_chk_976 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_977 (by omega) (by omega)))
                    else
                      (if h : i < 90167 then (if h : i < 90039 then checkRangeFast_sound ch2B_vst_chk_978 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_979 (by omega) (by omega)) else (if h : i < 90247 then checkRangeFast_sound ch2B_vst_chk_980 (by omega) (by omega) else (if h : i < 90337 then checkRangeFast_sound ch2B_vst_chk_981 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_982 (by omega) (by omega))))
          else
            if h : i < 97064 then
              if h : i < 93669 then
                if h : i < 92083 then
                  if h : i < 91154 then
                    (if h : i < 90773 then (if h : i < 90611 then (if h : i < 90528 then checkRangeFast_sound ch2B_vst_chk_983 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_984 (by omega) (by omega)) else (if h : i < 90690 then checkRangeFast_sound ch2B_vst_chk_985 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_986 (by omega) (by omega))) else (if h : i < 90967 then (if h : i < 90865 then checkRangeFast_sound ch2B_vst_chk_987 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_988 (by omega) (by omega)) else (if h : i < 91060 then checkRangeFast_sound ch2B_vst_chk_989 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_990 (by omega) (by omega))))
                  else
                    if h : i < 91574 then
                      (if h : i < 91381 then (if h : i < 91275 then checkRangeFast_sound ch2B_vst_chk_991 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_992 (by omega) (by omega)) else (if h : i < 91461 then checkRangeFast_sound ch2B_vst_chk_993 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_994 (by omega) (by omega)))
                    else
                      (if h : i < 91772 then (if h : i < 91678 then checkRangeFast_sound ch2B_vst_chk_995 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_996 (by omega) (by omega)) else (if h : i < 91882 then checkRangeFast_sound ch2B_vst_chk_997 (by omega) (by omega) else (if h : i < 91993 then checkRangeFast_sound ch2B_vst_chk_998 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_999 (by omega) (by omega))))
                else
                  if h : i < 92839 then
                    if h : i < 92441 then
                      (if h : i < 92266 then (if h : i < 92176 then checkRangeFast_sound ch2B_vst_chk_1000 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1001 (by omega) (by omega)) else (if h : i < 92348 then checkRangeFast_sound ch2B_vst_chk_1002 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1003 (by omega) (by omega)))
                    else
                      (if h : i < 92614 then (if h : i < 92538 then checkRangeFast_sound ch2B_vst_chk_1004 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1005 (by omega) (by omega)) else (if h : i < 92696 then checkRangeFast_sound ch2B_vst_chk_1006 (by omega) (by omega) else (if h : i < 92757 then checkRangeFast_sound ch2B_vst_chk_1007 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1008 (by omega) (by omega))))
                  else
                    if h : i < 93181 then
                      (if h : i < 93003 then (if h : i < 92928 then checkRangeFast_sound ch2B_vst_chk_1009 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1010 (by omega) (by omega)) else (if h : i < 93099 then checkRangeFast_sound ch2B_vst_chk_1011 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1012 (by omega) (by omega)))
                    else
                      (if h : i < 93388 then (if h : i < 93298 then checkRangeFast_sound ch2B_vst_chk_1013 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1014 (by omega) (by omega)) else (if h : i < 93492 then checkRangeFast_sound ch2B_vst_chk_1015 (by omega) (by omega) else (if h : i < 93583 then checkRangeFast_sound ch2B_vst_chk_1016 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1017 (by omega) (by omega))))
              else
                if h : i < 95304 then
                  if h : i < 94395 then
                    (if h : i < 94020 then (if h : i < 93847 then (if h : i < 93752 then checkRangeFast_sound ch2B_vst_chk_1018 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1019 (by omega) (by omega)) else (if h : i < 93918 then checkRangeFast_sound ch2B_vst_chk_1020 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1021 (by omega) (by omega))) else (if h : i < 94190 then (if h : i < 94104 then checkRangeFast_sound ch2B_vst_chk_1022 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1023 (by omega) (by omega)) else (if h : i < 94300 then checkRangeFast_sound ch2B_vst_chk_1024 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1025 (by omega) (by omega))))
                  else
                    if h : i < 94793 then
                      (if h : i < 94596 then (if h : i < 94495 then checkRangeFast_sound ch2B_vst_chk_1026 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1027 (by omega) (by omega)) else (if h : i < 94696 then checkRangeFast_sound ch2B_vst_chk_1028 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1029 (by omega) (by omega)))
                    else
                      (if h : i < 95022 then (if h : i < 94902 then checkRangeFast_sound ch2B_vst_chk_1030 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1031 (by omega) (by omega)) else (if h : i < 95127 then checkRangeFast_sound ch2B_vst_chk_1032 (by omega) (by omega) else (if h : i < 95226 then checkRangeFast_sound ch2B_vst_chk_1033 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1034 (by omega) (by omega))))
                else
                  if h : i < 96135 then
                    if h : i < 95686 then
                      (if h : i < 95528 then (if h : i < 95396 then checkRangeFast_sound ch2B_vst_chk_1035 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1036 (by omega) (by omega)) else (if h : i < 95606 then checkRangeFast_sound ch2B_vst_chk_1037 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1038 (by omega) (by omega)))
                    else
                      (if h : i < 95875 then (if h : i < 95758 then checkRangeFast_sound ch2B_vst_chk_1039 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1040 (by omega) (by omega)) else (if h : i < 95968 then checkRangeFast_sound ch2B_vst_chk_1041 (by omega) (by omega) else (if h : i < 96055 then checkRangeFast_sound ch2B_vst_chk_1042 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1043 (by omega) (by omega))))
                  else
                    if h : i < 96557 then
                      (if h : i < 96368 then (if h : i < 96261 then checkRangeFast_sound ch2B_vst_chk_1044 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1045 (by omega) (by omega)) else (if h : i < 96456 then checkRangeFast_sound ch2B_vst_chk_1046 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1047 (by omega) (by omega)))
                    else
                      (if h : i < 96798 then (if h : i < 96687 then checkRangeFast_sound ch2B_vst_chk_1048 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1049 (by omega) (by omega)) else (if h : i < 96889 then checkRangeFast_sound ch2B_vst_chk_1050 (by omega) (by omega) else (if h : i < 96972 then checkRangeFast_sound ch2B_vst_chk_1051 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1052 (by omega) (by omega))))
            else
              if h : i < 100180 then
                if h : i < 98823 then
                  if h : i < 97901 then
                    (if h : i < 97488 then (if h : i < 97272 then (if h : i < 97177 then checkRangeFast_sound ch2B_vst_chk_1053 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1054 (by omega) (by omega)) else (if h : i < 97376 then checkRangeFast_sound ch2B_vst_chk_1055 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1056 (by omega) (by omega))) else (if h : i < 97691 then (if h : i < 97596 then checkRangeFast_sound ch2B_vst_chk_1057 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1058 (by omega) (by omega)) else (if h : i < 97778 then checkRangeFast_sound ch2B_vst_chk_1059 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1060 (by omega) (by omega))))
                  else
                    if h : i < 98304 then
                      (if h : i < 98108 then (if h : i < 98007 then checkRangeFast_sound ch2B_vst_chk_1061 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1062 (by omega) (by omega)) else (if h : i < 98219 then checkRangeFast_sound ch2B_vst_chk_1063 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1064 (by omega) (by omega)))
                    else
                      (if h : i < 98531 then (if h : i < 98422 then checkRangeFast_sound ch2B_vst_chk_1065 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1066 (by omega) (by omega)) else (if h : i < 98636 then checkRangeFast_sound ch2B_vst_chk_1067 (by omega) (by omega) else (if h : i < 98727 then checkRangeFast_sound ch2B_vst_chk_1068 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1069 (by omega) (by omega))))
                else
                  if h : i < 99771 then
                    if h : i < 99240 then
                      (if h : i < 99029 then (if h : i < 98927 then checkRangeFast_sound ch2B_vst_chk_1070 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1071 (by omega) (by omega)) else (if h : i < 99121 then checkRangeFast_sound ch2B_vst_chk_1072 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1073 (by omega) (by omega)))
                    else
                      (if h : i < 99458 then (if h : i < 99368 then checkRangeFast_sound ch2B_vst_chk_1074 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1075 (by omega) (by omega)) else (if h : i < 99556 then checkRangeFast_sound ch2B_vst_chk_1076 (by omega) (by omega) else (if h : i < 99655 then checkRangeFast_sound ch2B_vst_chk_1077 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1078 (by omega) (by omega))))
                  else
                    if h : i < 99905 then
                      (if h : i < 99834 then (if h : i < 99809 then checkRangeFast_sound ch2B_vst_chk_1079 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1080 (by omega) (by omega)) else (if h : i < 99871 then checkRangeFast_sound ch2B_vst_chk_1081 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1082 (by omega) (by omega)))
                    else
                      (if h : i < 100011 then (if h : i < 99961 then checkRangeFast_sound ch2B_vst_chk_1083 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1084 (by omega) (by omega)) else (if h : i < 100062 then checkRangeFast_sound ch2B_vst_chk_1085 (by omega) (by omega) else (if h : i < 100114 then checkRangeFast_sound ch2B_vst_chk_1086 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1087 (by omega) (by omega))))
              else
                if h : i < 101389 then
                  if h : i < 100749 then
                    if h : i < 100429 then
                      (if h : i < 100304 then (if h : i < 100242 then checkRangeFast_sound ch2B_vst_chk_1088 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1089 (by omega) (by omega)) else (if h : i < 100366 then checkRangeFast_sound ch2B_vst_chk_1090 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1091 (by omega) (by omega)))
                    else
                      (if h : i < 100584 then (if h : i < 100494 then checkRangeFast_sound ch2B_vst_chk_1092 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1093 (by omega) (by omega)) else (if h : i < 100644 then checkRangeFast_sound ch2B_vst_chk_1094 (by omega) (by omega) else (if h : i < 100692 then checkRangeFast_sound ch2B_vst_chk_1095 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1096 (by omega) (by omega))))
                  else
                    if h : i < 101039 then
                      (if h : i < 100877 then (if h : i < 100807 then checkRangeFast_sound ch2B_vst_chk_1097 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1098 (by omega) (by omega)) else (if h : i < 100958 then checkRangeFast_sound ch2B_vst_chk_1099 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1100 (by omega) (by omega)))
                    else
                      (if h : i < 101177 then (if h : i < 101111 then checkRangeFast_sound ch2B_vst_chk_1101 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1102 (by omega) (by omega)) else (if h : i < 101246 then checkRangeFast_sound ch2B_vst_chk_1103 (by omega) (by omega) else (if h : i < 101319 then checkRangeFast_sound ch2B_vst_chk_1104 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1105 (by omega) (by omega))))
                else
                  if h : i < 102091 then
                    if h : i < 101710 then
                      (if h : i < 101527 then (if h : i < 101456 then checkRangeFast_sound ch2B_vst_chk_1106 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1107 (by omega) (by omega)) else (if h : i < 101629 then checkRangeFast_sound ch2B_vst_chk_1108 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1109 (by omega) (by omega)))
                    else
                      (if h : i < 101866 then (if h : i < 101770 then checkRangeFast_sound ch2B_vst_chk_1110 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1111 (by omega) (by omega)) else (if h : i < 101936 then checkRangeFast_sound ch2B_vst_chk_1112 (by omega) (by omega) else (if h : i < 102006 then checkRangeFast_sound ch2B_vst_chk_1113 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1114 (by omega) (by omega))))
                  else
                    if h : i < 102410 then
                      (if h : i < 102265 then (if h : i < 102172 then checkRangeFast_sound ch2B_vst_chk_1115 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1116 (by omega) (by omega)) else (if h : i < 102343 then checkRangeFast_sound ch2B_vst_chk_1117 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1118 (by omega) (by omega)))
                    else
                      (if h : i < 102602 then (if h : i < 102501 then checkRangeFast_sound ch2B_vst_chk_1119 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1120 (by omega) (by omega)) else (if h : i < 102682 then checkRangeFast_sound ch2B_vst_chk_1121 (by omega) (by omega) else (if h : i < 102762 then checkRangeFast_sound ch2B_vst_chk_1122 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1123 (by omega) (by omega))))

private theorem ch2B_vst_all_2 : ∀ i, 102859 ≤ i → i < 166630 → (checkVStepAt ch2B_Ns ch2B_Nrcp ch2B_vecs ch2B_stepTbl ch2B_vStep) i = true := fun i hlo hi =>
        if h : i < 133390 then
          if h : i < 118010 then
            if h : i < 110026 then
              if h : i < 106326 then
                if h : i < 104493 then
                  if h : i < 103574 then
                    (if h : i < 103231 then (if h : i < 103063 then (if h : i < 102955 then checkRangeFast_sound ch2B_vst_chk_1124 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1125 (by omega) (by omega)) else (if h : i < 103140 then checkRangeFast_sound ch2B_vst_chk_1126 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1127 (by omega) (by omega))) else (if h : i < 103403 then (if h : i < 103322 then checkRangeFast_sound ch2B_vst_chk_1128 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1129 (by omega) (by omega)) else (if h : i < 103501 then checkRangeFast_sound ch2B_vst_chk_1130 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1131 (by omega) (by omega))))
                  else
                    if h : i < 104007 then
                      (if h : i < 103768 then (if h : i < 103660 then checkRangeFast_sound ch2B_vst_chk_1132 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1133 (by omega) (by omega)) else (if h : i < 103882 then checkRangeFast_sound ch2B_vst_chk_1134 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1135 (by omega) (by omega)))
                    else
                      (if h : i < 104197 then (if h : i < 104109 then checkRangeFast_sound ch2B_vst_chk_1136 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1137 (by omega) (by omega)) else (if h : i < 104303 then checkRangeFast_sound ch2B_vst_chk_1138 (by omega) (by omega) else (if h : i < 104405 then checkRangeFast_sound ch2B_vst_chk_1139 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1140 (by omega) (by omega))))
                else
                  if h : i < 105413 then
                    if h : i < 104889 then
                      (if h : i < 104681 then (if h : i < 104597 then checkRangeFast_sound ch2B_vst_chk_1141 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1142 (by omega) (by omega)) else (if h : i < 104785 then checkRangeFast_sound ch2B_vst_chk_1143 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1144 (by omega) (by omega)))
                    else
                      (if h : i < 105134 then (if h : i < 105012 then checkRangeFast_sound ch2B_vst_chk_1145 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1146 (by omega) (by omega)) else (if h : i < 105257 then checkRangeFast_sound ch2B_vst_chk_1147 (by omega) (by omega) else (if h : i < 105342 then checkRangeFast_sound ch2B_vst_chk_1148 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1149 (by omega) (by omega))))
                  else
                    if h : i < 105799 then
                      (if h : i < 105604 then (if h : i < 105514 then checkRangeFast_sound ch2B_vst_chk_1150 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1151 (by omega) (by omega)) else (if h : i < 105702 then checkRangeFast_sound ch2B_vst_chk_1152 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1153 (by omega) (by omega)))
                    else
                      (if h : i < 105988 then (if h : i < 105882 then checkRangeFast_sound ch2B_vst_chk_1154 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1155 (by omega) (by omega)) else (if h : i < 106103 then checkRangeFast_sound ch2B_vst_chk_1156 (by omega) (by omega) else (if h : i < 106192 then checkRangeFast_sound ch2B_vst_chk_1157 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1158 (by omega) (by omega))))
              else
                if h : i < 108123 then
                  if h : i < 107162 then
                    (if h : i < 106747 then (if h : i < 106574 then (if h : i < 106447 then checkRangeFast_sound ch2B_vst_chk_1159 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1160 (by omega) (by omega)) else (if h : i < 106688 then checkRangeFast_sound ch2B_vst_chk_1161 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1162 (by omega) (by omega))) else (if h : i < 106945 then (if h : i < 106849 then checkRangeFast_sound ch2B_vst_chk_1163 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1164 (by omega) (by omega)) else (if h : i < 107059 then checkRangeFast_sound ch2B_vst_chk_1165 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1166 (by omega) (by omega))))
                  else
                    if h : i < 107548 then
                      (if h : i < 107353 then (if h : i < 107258 then checkRangeFast_sound ch2B_vst_chk_1167 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1168 (by omega) (by omega)) else (if h : i < 107461 then checkRangeFast_sound ch2B_vst_chk_1169 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1170 (by omega) (by omega)))
                    else
                      (if h : i < 107757 then (if h : i < 107654 then checkRangeFast_sound ch2B_vst_chk_1171 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1172 (by omega) (by omega)) else (if h : i < 107882 then checkRangeFast_sound ch2B_vst_chk_1173 (by omega) (by omega) else (if h : i < 107991 then checkRangeFast_sound ch2B_vst_chk_1174 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1175 (by omega) (by omega))))
                else
                  if h : i < 108978 then
                    if h : i < 108478 then
                      (if h : i < 108319 then (if h : i < 108221 then checkRangeFast_sound ch2B_vst_chk_1176 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1177 (by omega) (by omega)) else (if h : i < 108381 then checkRangeFast_sound ch2B_vst_chk_1178 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1179 (by omega) (by omega)))
                    else
                      (if h : i < 108686 then (if h : i < 108597 then checkRangeFast_sound ch2B_vst_chk_1180 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1181 (by omega) (by omega)) else (if h : i < 108781 then checkRangeFast_sound ch2B_vst_chk_1182 (by omega) (by omega) else (if h : i < 108878 then checkRangeFast_sound ch2B_vst_chk_1183 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1184 (by omega) (by omega))))
                  else
                    if h : i < 109407 then
                      (if h : i < 109179 then (if h : i < 109077 then checkRangeFast_sound ch2B_vst_chk_1185 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1186 (by omega) (by omega)) else (if h : i < 109295 then checkRangeFast_sound ch2B_vst_chk_1187 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1188 (by omega) (by omega)))
                    else
                      (if h : i < 109664 then (if h : i < 109529 then checkRangeFast_sound ch2B_vst_chk_1189 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1190 (by omega) (by omega)) else (if h : i < 109787 then checkRangeFast_sound ch2B_vst_chk_1191 (by omega) (by omega) else (if h : i < 109910 then checkRangeFast_sound ch2B_vst_chk_1192 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1193 (by omega) (by omega))))
            else
              if h : i < 114087 then
                if h : i < 111992 then
                  if h : i < 110924 then
                    (if h : i < 110468 then (if h : i < 110243 then (if h : i < 110141 then checkRangeFast_sound ch2B_vst_chk_1194 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1195 (by omega) (by omega)) else (if h : i < 110357 then checkRangeFast_sound ch2B_vst_chk_1196 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1197 (by omega) (by omega))) else (if h : i < 110717 then (if h : i < 110588 then checkRangeFast_sound ch2B_vst_chk_1198 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1199 (by omega) (by omega)) else (if h : i < 110823 then checkRangeFast_sound ch2B_vst_chk_1200 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1201 (by omega) (by omega))))
                  else
                    if h : i < 111434 then
                      (if h : i < 111167 then (if h : i < 111039 then checkRangeFast_sound ch2B_vst_chk_1202 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1203 (by omega) (by omega)) else (if h : i < 111303 then checkRangeFast_sound ch2B_vst_chk_1204 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1205 (by omega) (by omega)))
                    else
                      (if h : i < 111672 then (if h : i < 111562 then checkRangeFast_sound ch2B_vst_chk_1206 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1207 (by omega) (by omega)) else (if h : i < 111784 then checkRangeFast_sound ch2B_vst_chk_1208 (by omega) (by omega) else (if h : i < 111886 then checkRangeFast_sound ch2B_vst_chk_1209 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1210 (by omega) (by omega))))
                else
                  if h : i < 112966 then
                    if h : i < 112407 then
                      (if h : i < 112217 then (if h : i < 112120 then checkRangeFast_sound ch2B_vst_chk_1211 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1212 (by omega) (by omega)) else (if h : i < 112306 then checkRangeFast_sound ch2B_vst_chk_1213 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1214 (by omega) (by omega)))
                    else
                      (if h : i < 112625 then (if h : i < 112521 then checkRangeFast_sound ch2B_vst_chk_1215 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1216 (by omega) (by omega)) else (if h : i < 112711 then checkRangeFast_sound ch2B_vst_chk_1217 (by omega) (by omega) else (if h : i < 112822 then checkRangeFast_sound ch2B_vst_chk_1218 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1219 (by omega) (by omega))))
                  else
                    if h : i < 113465 then
                      (if h : i < 113226 then (if h : i < 113096 then checkRangeFast_sound ch2B_vst_chk_1220 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1221 (by omega) (by omega)) else (if h : i < 113367 then checkRangeFast_sound ch2B_vst_chk_1222 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1223 (by omega) (by omega)))
                    else
                      (if h : i < 113717 then (if h : i < 113585 then checkRangeFast_sound ch2B_vst_chk_1224 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1225 (by omega) (by omega)) else (if h : i < 113838 then checkRangeFast_sound ch2B_vst_chk_1226 (by omega) (by omega) else (if h : i < 113946 then checkRangeFast_sound ch2B_vst_chk_1227 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1228 (by omega) (by omega))))
              else
                if h : i < 115994 then
                  if h : i < 114982 then
                    (if h : i < 114500 then (if h : i < 114283 then (if h : i < 114186 then checkRangeFast_sound ch2B_vst_chk_1229 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1230 (by omega) (by omega)) else (if h : i < 114379 then checkRangeFast_sound ch2B_vst_chk_1231 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1232 (by omega) (by omega))) else (if h : i < 114754 then (if h : i < 114629 then checkRangeFast_sound ch2B_vst_chk_1233 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1234 (by omega) (by omega)) else (if h : i < 114867 then checkRangeFast_sound ch2B_vst_chk_1235 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1236 (by omega) (by omega))))
                  else
                    if h : i < 115430 then
                      (if h : i < 115193 then (if h : i < 115099 then checkRangeFast_sound ch2B_vst_chk_1237 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1238 (by omega) (by omega)) else (if h : i < 115308 then checkRangeFast_sound ch2B_vst_chk_1239 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1240 (by omega) (by omega)))
                    else
                      (if h : i < 115683 then (if h : i < 115549 then checkRangeFast_sound ch2B_vst_chk_1241 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1242 (by omega) (by omega)) else (if h : i < 115792 then checkRangeFast_sound ch2B_vst_chk_1243 (by omega) (by omega) else (if h : i < 115898 then checkRangeFast_sound ch2B_vst_chk_1244 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1245 (by omega) (by omega))))
                else
                  if h : i < 117012 then
                    if h : i < 116454 then
                      (if h : i < 116206 then (if h : i < 116097 then checkRangeFast_sound ch2B_vst_chk_1246 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1247 (by omega) (by omega)) else (if h : i < 116328 then checkRangeFast_sound ch2B_vst_chk_1248 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1249 (by omega) (by omega)))
                    else
                      (if h : i < 116668 then (if h : i < 116561 then checkRangeFast_sound ch2B_vst_chk_1250 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1251 (by omega) (by omega)) else (if h : i < 116776 then checkRangeFast_sound ch2B_vst_chk_1252 (by omega) (by omega) else (if h : i < 116893 then checkRangeFast_sound ch2B_vst_chk_1253 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1254 (by omega) (by omega))))
                  else
                    if h : i < 117438 then
                      (if h : i < 117227 then (if h : i < 117137 then checkRangeFast_sound ch2B_vst_chk_1255 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1256 (by omega) (by omega)) else (if h : i < 117320 then checkRangeFast_sound ch2B_vst_chk_1257 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1258 (by omega) (by omega)))
                    else
                      (if h : i < 117674 then (if h : i < 117537 then checkRangeFast_sound ch2B_vst_chk_1259 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1260 (by omega) (by omega)) else (if h : i < 117780 then checkRangeFast_sound ch2B_vst_chk_1261 (by omega) (by omega) else (if h : i < 117893 then checkRangeFast_sound ch2B_vst_chk_1262 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1263 (by omega) (by omega))))
          else
            if h : i < 126149 then
              if h : i < 122009 then
                if h : i < 119852 then
                  if h : i < 118820 then
                    (if h : i < 118408 then (if h : i < 118242 then (if h : i < 118119 then checkRangeFast_sound ch2B_vst_chk_1264 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1265 (by omega) (by omega)) else (if h : i < 118334 then checkRangeFast_sound ch2B_vst_chk_1266 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1267 (by omega) (by omega))) else (if h : i < 118617 then (if h : i < 118516 then checkRangeFast_sound ch2B_vst_chk_1268 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1269 (by omega) (by omega)) else (if h : i < 118723 then checkRangeFast_sound ch2B_vst_chk_1270 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1271 (by omega) (by omega))))
                  else
                    if h : i < 119329 then
                      (if h : i < 119077 then (if h : i < 118954 then checkRangeFast_sound ch2B_vst_chk_1272 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1273 (by omega) (by omega)) else (if h : i < 119202 then checkRangeFast_sound ch2B_vst_chk_1274 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1275 (by omega) (by omega)))
                    else
                      (if h : i < 119508 then (if h : i < 119411 then checkRangeFast_sound ch2B_vst_chk_1276 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1277 (by omega) (by omega)) else (if h : i < 119612 then checkRangeFast_sound ch2B_vst_chk_1278 (by omega) (by omega) else (if h : i < 119738 then checkRangeFast_sound ch2B_vst_chk_1279 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1280 (by omega) (by omega))))
                else
                  if h : i < 120947 then
                    if h : i < 120330 then
                      (if h : i < 120079 then (if h : i < 119955 then checkRangeFast_sound ch2B_vst_chk_1281 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1282 (by omega) (by omega)) else (if h : i < 120191 then checkRangeFast_sound ch2B_vst_chk_1283 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1284 (by omega) (by omega)))
                    else
                      (if h : i < 120584 then (if h : i < 120443 then checkRangeFast_sound ch2B_vst_chk_1285 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1286 (by omega) (by omega)) else (if h : i < 120701 then checkRangeFast_sound ch2B_vst_chk_1287 (by omega) (by omega) else (if h : i < 120811 then checkRangeFast_sound ch2B_vst_chk_1288 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1289 (by omega) (by omega))))
                  else
                    if h : i < 121429 then
                      (if h : i < 121201 then (if h : i < 121078 then checkRangeFast_sound ch2B_vst_chk_1290 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1291 (by omega) (by omega)) else (if h : i < 121326 then checkRangeFast_sound ch2B_vst_chk_1292 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1293 (by omega) (by omega)))
                    else
                      (if h : i < 121653 then (if h : i < 121536 then checkRangeFast_sound ch2B_vst_chk_1294 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1295 (by omega) (by omega)) else (if h : i < 121753 then checkRangeFast_sound ch2B_vst_chk_1296 (by omega) (by omega) else (if h : i < 121889 then checkRangeFast_sound ch2B_vst_chk_1297 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1298 (by omega) (by omega))))
              else
                if h : i < 124004 then
                  if h : i < 122921 then
                    (if h : i < 122497 then (if h : i < 122264 then (if h : i < 122147 then checkRangeFast_sound ch2B_vst_chk_1299 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1300 (by omega) (by omega)) else (if h : i < 122395 then checkRangeFast_sound ch2B_vst_chk_1301 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1302 (by omega) (by omega))) else (if h : i < 122711 then (if h : i < 122592 then checkRangeFast_sound ch2B_vst_chk_1303 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1304 (by omega) (by omega)) else (if h : i < 122816 then checkRangeFast_sound ch2B_vst_chk_1305 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1306 (by omega) (by omega))))
                  else
                    if h : i < 123360 then
                      (if h : i < 123133 then (if h : i < 123036 then checkRangeFast_sound ch2B_vst_chk_1307 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1308 (by omega) (by omega)) else (if h : i < 123255 then checkRangeFast_sound ch2B_vst_chk_1309 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1310 (by omega) (by omega)))
                    else
                      (if h : i < 123598 then (if h : i < 123466 then checkRangeFast_sound ch2B_vst_chk_1311 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1312 (by omega) (by omega)) else (if h : i < 123721 then checkRangeFast_sound ch2B_vst_chk_1313 (by omega) (by omega) else (if h : i < 123856 then checkRangeFast_sound ch2B_vst_chk_1314 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1315 (by omega) (by omega))))
                else
                  if h : i < 125063 then
                    if h : i < 124438 then
                      (if h : i < 124229 then (if h : i < 124115 then checkRangeFast_sound ch2B_vst_chk_1316 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1317 (by omega) (by omega)) else (if h : i < 124334 then checkRangeFast_sound ch2B_vst_chk_1318 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1319 (by omega) (by omega)))
                    else
                      (if h : i < 124707 then (if h : i < 124574 then checkRangeFast_sound ch2B_vst_chk_1320 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1321 (by omega) (by omega)) else (if h : i < 124808 then checkRangeFast_sound ch2B_vst_chk_1322 (by omega) (by omega) else (if h : i < 124964 then checkRangeFast_sound ch2B_vst_chk_1323 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1324 (by omega) (by omega))))
                  else
                    if h : i < 125546 then
                      (if h : i < 125314 then (if h : i < 125172 then checkRangeFast_sound ch2B_vst_chk_1325 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1326 (by omega) (by omega)) else (if h : i < 125430 then checkRangeFast_sound ch2B_vst_chk_1327 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1328 (by omega) (by omega)))
                    else
                      (if h : i < 125795 then (if h : i < 125665 then checkRangeFast_sound ch2B_vst_chk_1329 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1330 (by omega) (by omega)) else (if h : i < 125916 then checkRangeFast_sound ch2B_vst_chk_1331 (by omega) (by omega) else (if h : i < 126039 then checkRangeFast_sound ch2B_vst_chk_1332 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1333 (by omega) (by omega))))
            else
              if h : i < 129572 then
                if h : i < 127803 then
                  if h : i < 127111 then
                    (if h : i < 126659 then (if h : i < 126390 then (if h : i < 126282 then checkRangeFast_sound ch2B_vst_chk_1334 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1335 (by omega) (by omega)) else (if h : i < 126521 then checkRangeFast_sound ch2B_vst_chk_1336 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1337 (by omega) (by omega))) else (if h : i < 126909 then (if h : i < 126786 then checkRangeFast_sound ch2B_vst_chk_1338 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1339 (by omega) (by omega)) else (if h : i < 127050 then checkRangeFast_sound ch2B_vst_chk_1340 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1341 (by omega) (by omega))))
                  else
                    if h : i < 127396 then
                      (if h : i < 127247 then (if h : i < 127165 then checkRangeFast_sound ch2B_vst_chk_1342 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1343 (by omega) (by omega)) else (if h : i < 127328 then checkRangeFast_sound ch2B_vst_chk_1344 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1345 (by omega) (by omega)))
                    else
                      (if h : i < 127551 then (if h : i < 127467 then checkRangeFast_sound ch2B_vst_chk_1346 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1347 (by omega) (by omega)) else (if h : i < 127641 then checkRangeFast_sound ch2B_vst_chk_1348 (by omega) (by omega) else (if h : i < 127738 then checkRangeFast_sound ch2B_vst_chk_1349 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1350 (by omega) (by omega))))
                else
                  if h : i < 128674 then
                    if h : i < 128178 then
                      (if h : i < 127991 then (if h : i < 127897 then checkRangeFast_sound ch2B_vst_chk_1351 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1352 (by omega) (by omega)) else (if h : i < 128084 then checkRangeFast_sound ch2B_vst_chk_1353 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1354 (by omega) (by omega)))
                    else
                      (if h : i < 128378 then (if h : i < 128278 then checkRangeFast_sound ch2B_vst_chk_1355 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1356 (by omega) (by omega)) else (if h : i < 128480 then checkRangeFast_sound ch2B_vst_chk_1357 (by omega) (by omega) else (if h : i < 128580 then checkRangeFast_sound ch2B_vst_chk_1358 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1359 (by omega) (by omega))))
                  else
                    if h : i < 129079 then
                      (if h : i < 128847 then (if h : i < 128758 then checkRangeFast_sound ch2B_vst_chk_1360 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1361 (by omega) (by omega)) else (if h : i < 128961 then checkRangeFast_sound ch2B_vst_chk_1362 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1363 (by omega) (by omega)))
                    else
                      (if h : i < 129277 then (if h : i < 129184 then checkRangeFast_sound ch2B_vst_chk_1364 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1365 (by omega) (by omega)) else (if h : i < 129381 then checkRangeFast_sound ch2B_vst_chk_1366 (by omega) (by omega) else (if h : i < 129481 then checkRangeFast_sound ch2B_vst_chk_1367 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1368 (by omega) (by omega))))
              else
                if h : i < 131473 then
                  if h : i < 130520 then
                    if h : i < 130006 then
                      (if h : i < 129792 then (if h : i < 129676 then checkRangeFast_sound ch2B_vst_chk_1369 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1370 (by omega) (by omega)) else (if h : i < 129907 then checkRangeFast_sound ch2B_vst_chk_1371 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1372 (by omega) (by omega)))
                    else
                      (if h : i < 130205 then (if h : i < 130086 then checkRangeFast_sound ch2B_vst_chk_1373 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1374 (by omega) (by omega)) else (if h : i < 130303 then checkRangeFast_sound ch2B_vst_chk_1375 (by omega) (by omega) else (if h : i < 130428 then checkRangeFast_sound ch2B_vst_chk_1376 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1377 (by omega) (by omega))))
                  else
                    if h : i < 130953 then
                      (if h : i < 130735 then (if h : i < 130618 then checkRangeFast_sound ch2B_vst_chk_1378 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1379 (by omega) (by omega)) else (if h : i < 130847 then checkRangeFast_sound ch2B_vst_chk_1380 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1381 (by omega) (by omega)))
                    else
                      (if h : i < 131163 then (if h : i < 131066 then checkRangeFast_sound ch2B_vst_chk_1382 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1383 (by omega) (by omega)) else (if h : i < 131278 then checkRangeFast_sound ch2B_vst_chk_1384 (by omega) (by omega) else (if h : i < 131371 then checkRangeFast_sound ch2B_vst_chk_1385 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1386 (by omega) (by omega))))
                else
                  if h : i < 132416 then
                    if h : i < 131894 then
                      (if h : i < 131703 then (if h : i < 131587 then checkRangeFast_sound ch2B_vst_chk_1387 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1388 (by omega) (by omega)) else (if h : i < 131801 then checkRangeFast_sound ch2B_vst_chk_1389 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1390 (by omega) (by omega)))
                    else
                      (if h : i < 132120 then (if h : i < 132005 then checkRangeFast_sound ch2B_vst_chk_1391 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1392 (by omega) (by omega)) else (if h : i < 132224 then checkRangeFast_sound ch2B_vst_chk_1393 (by omega) (by omega) else (if h : i < 132331 then checkRangeFast_sound ch2B_vst_chk_1394 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1395 (by omega) (by omega))))
                  else
                    if h : i < 132807 then
                      (if h : i < 132616 then (if h : i < 132497 then checkRangeFast_sound ch2B_vst_chk_1396 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1397 (by omega) (by omega)) else (if h : i < 132713 then checkRangeFast_sound ch2B_vst_chk_1398 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1399 (by omega) (by omega)))
                    else
                      (if h : i < 133077 then (if h : i < 132937 then checkRangeFast_sound ch2B_vst_chk_1400 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1401 (by omega) (by omega)) else (if h : i < 133206 then checkRangeFast_sound ch2B_vst_chk_1402 (by omega) (by omega) else (if h : i < 133286 then checkRangeFast_sound ch2B_vst_chk_1403 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1404 (by omega) (by omega))))
        else
          if h : i < 149770 then
            if h : i < 141371 then
              if h : i < 137360 then
                if h : i < 135259 then
                  if h : i < 134280 then
                    (if h : i < 133845 then (if h : i < 133604 then (if h : i < 133500 then checkRangeFast_sound ch2B_vst_chk_1405 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1406 (by omega) (by omega)) else (if h : i < 133719 then checkRangeFast_sound ch2B_vst_chk_1407 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1408 (by omega) (by omega))) else (if h : i < 134045 then (if h : i < 133925 then checkRangeFast_sound ch2B_vst_chk_1409 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1410 (by omega) (by omega)) else (if h : i < 134171 then checkRangeFast_sound ch2B_vst_chk_1411 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1412 (by omega) (by omega))))
                  else
                    if h : i < 134726 then
                      (if h : i < 134488 then (if h : i < 134394 then checkRangeFast_sound ch2B_vst_chk_1413 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1414 (by omega) (by omega)) else (if h : i < 134623 then checkRangeFast_sound ch2B_vst_chk_1415 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1416 (by omega) (by omega)))
                    else
                      (if h : i < 134953 then (if h : i < 134853 then checkRangeFast_sound ch2B_vst_chk_1417 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1418 (by omega) (by omega)) else (if h : i < 135085 then checkRangeFast_sound ch2B_vst_chk_1419 (by omega) (by omega) else (if h : i < 135175 then checkRangeFast_sound ch2B_vst_chk_1420 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1421 (by omega) (by omega))))
                else
                  if h : i < 136270 then
                    if h : i < 135713 then
                      (if h : i < 135478 then (if h : i < 135360 then checkRangeFast_sound ch2B_vst_chk_1422 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1423 (by omega) (by omega)) else (if h : i < 135592 then checkRangeFast_sound ch2B_vst_chk_1424 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1425 (by omega) (by omega)))
                    else
                      (if h : i < 135937 then (if h : i < 135824 then checkRangeFast_sound ch2B_vst_chk_1426 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1427 (by omega) (by omega)) else (if h : i < 136049 then checkRangeFast_sound ch2B_vst_chk_1428 (by omega) (by omega) else (if h : i < 136163 then checkRangeFast_sound ch2B_vst_chk_1429 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1430 (by omega) (by omega))))
                  else
                    if h : i < 136775 then
                      (if h : i < 136523 then (if h : i < 136396 then checkRangeFast_sound ch2B_vst_chk_1431 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1432 (by omega) (by omega)) else (if h : i < 136634 then checkRangeFast_sound ch2B_vst_chk_1433 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1434 (by omega) (by omega)))
                    else
                      (if h : i < 137031 then (if h : i < 136899 then checkRangeFast_sound ch2B_vst_chk_1435 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1436 (by omega) (by omega)) else (if h : i < 137147 then checkRangeFast_sound ch2B_vst_chk_1437 (by omega) (by omega) else (if h : i < 137257 then checkRangeFast_sound ch2B_vst_chk_1438 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1439 (by omega) (by omega))))
              else
                if h : i < 139367 then
                  if h : i < 138315 then
                    (if h : i < 137818 then (if h : i < 137574 then (if h : i < 137456 then checkRangeFast_sound ch2B_vst_chk_1440 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1441 (by omega) (by omega)) else (if h : i < 137691 then checkRangeFast_sound ch2B_vst_chk_1442 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1443 (by omega) (by omega))) else (if h : i < 138072 then (if h : i < 137931 then checkRangeFast_sound ch2B_vst_chk_1444 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1445 (by omega) (by omega)) else (if h : i < 138186 then checkRangeFast_sound ch2B_vst_chk_1446 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1447 (by omega) (by omega))))
                  else
                    if h : i < 138744 then
                      (if h : i < 138507 then (if h : i < 138404 then checkRangeFast_sound ch2B_vst_chk_1448 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1449 (by omega) (by omega)) else (if h : i < 138609 then checkRangeFast_sound ch2B_vst_chk_1450 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1451 (by omega) (by omega)))
                    else
                      (if h : i < 138995 then (if h : i < 138859 then checkRangeFast_sound ch2B_vst_chk_1452 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1453 (by omega) (by omega)) else (if h : i < 139129 then checkRangeFast_sound ch2B_vst_chk_1454 (by omega) (by omega) else (if h : i < 139261 then checkRangeFast_sound ch2B_vst_chk_1455 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1456 (by omega) (by omega))))
                else
                  if h : i < 140353 then
                    if h : i < 139826 then
                      (if h : i < 139616 then (if h : i < 139496 then checkRangeFast_sound ch2B_vst_chk_1457 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1458 (by omega) (by omega)) else (if h : i < 139734 then checkRangeFast_sound ch2B_vst_chk_1459 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1460 (by omega) (by omega)))
                    else
                      (if h : i < 140038 then (if h : i < 139920 then checkRangeFast_sound ch2B_vst_chk_1461 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1462 (by omega) (by omega)) else (if h : i < 140134 then checkRangeFast_sound ch2B_vst_chk_1463 (by omega) (by omega) else (if h : i < 140255 then checkRangeFast_sound ch2B_vst_chk_1464 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1465 (by omega) (by omega))))
                  else
                    if h : i < 140801 then
                      (if h : i < 140595 then (if h : i < 140468 then checkRangeFast_sound ch2B_vst_chk_1466 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1467 (by omega) (by omega)) else (if h : i < 140702 then checkRangeFast_sound ch2B_vst_chk_1468 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1469 (by omega) (by omega)))
                    else
                      (if h : i < 141000 then (if h : i < 140908 then checkRangeFast_sound ch2B_vst_chk_1470 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1471 (by omega) (by omega)) else (if h : i < 141118 then checkRangeFast_sound ch2B_vst_chk_1472 (by omega) (by omega) else (if h : i < 141258 then checkRangeFast_sound ch2B_vst_chk_1473 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1474 (by omega) (by omega))))
            else
              if h : i < 145561 then
                if h : i < 143424 then
                  if h : i < 142313 then
                    (if h : i < 141887 then (if h : i < 141628 then (if h : i < 141487 then checkRangeFast_sound ch2B_vst_chk_1475 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1476 (by omega) (by omega)) else (if h : i < 141754 then checkRangeFast_sound ch2B_vst_chk_1477 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1478 (by omega) (by omega))) else (if h : i < 142098 then (if h : i < 141994 then checkRangeFast_sound ch2B_vst_chk_1479 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1480 (by omega) (by omega)) else (if h : i < 142205 then checkRangeFast_sound ch2B_vst_chk_1481 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1482 (by omega) (by omega))))
                  else
                    if h : i < 142785 then
                      (if h : i < 142541 then (if h : i < 142427 then checkRangeFast_sound ch2B_vst_chk_1483 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1484 (by omega) (by omega)) else (if h : i < 142641 then checkRangeFast_sound ch2B_vst_chk_1485 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1486 (by omega) (by omega)))
                    else
                      (if h : i < 143048 then (if h : i < 142913 then checkRangeFast_sound ch2B_vst_chk_1487 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1488 (by omega) (by omega)) else (if h : i < 143160 then checkRangeFast_sound ch2B_vst_chk_1489 (by omega) (by omega) else (if h : i < 143307 then checkRangeFast_sound ch2B_vst_chk_1490 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1491 (by omega) (by omega))))
                else
                  if h : i < 144535 then
                    if h : i < 143888 then
                      (if h : i < 143659 then (if h : i < 143556 then checkRangeFast_sound ch2B_vst_chk_1492 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1493 (by omega) (by omega)) else (if h : i < 143783 then checkRangeFast_sound ch2B_vst_chk_1494 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1495 (by omega) (by omega)))
                    else
                      (if h : i < 144144 then (if h : i < 144029 then checkRangeFast_sound ch2B_vst_chk_1496 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1497 (by omega) (by omega)) else (if h : i < 144281 then checkRangeFast_sound ch2B_vst_chk_1498 (by omega) (by omega) else (if h : i < 144404 then checkRangeFast_sound ch2B_vst_chk_1499 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1500 (by omega) (by omega))))
                  else
                    if h : i < 145026 then
                      (if h : i < 144790 then (if h : i < 144655 then checkRangeFast_sound ch2B_vst_chk_1501 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1502 (by omega) (by omega)) else (if h : i < 144897 then checkRangeFast_sound ch2B_vst_chk_1503 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1504 (by omega) (by omega)))
                    else
                      (if h : i < 145262 then (if h : i < 145154 then checkRangeFast_sound ch2B_vst_chk_1505 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1506 (by omega) (by omega)) else (if h : i < 145365 then checkRangeFast_sound ch2B_vst_chk_1507 (by omega) (by omega) else (if h : i < 145451 then checkRangeFast_sound ch2B_vst_chk_1508 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1509 (by omega) (by omega))))
              else
                if h : i < 147561 then
                  if h : i < 146481 then
                    (if h : i < 146013 then (if h : i < 145774 then (if h : i < 145675 then checkRangeFast_sound ch2B_vst_chk_1510 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1511 (by omega) (by omega)) else (if h : i < 145888 then checkRangeFast_sound ch2B_vst_chk_1512 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1513 (by omega) (by omega))) else (if h : i < 146244 then (if h : i < 146137 then checkRangeFast_sound ch2B_vst_chk_1514 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1515 (by omega) (by omega)) else (if h : i < 146357 then checkRangeFast_sound ch2B_vst_chk_1516 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1517 (by omega) (by omega))))
                  else
                    if h : i < 146968 then
                      (if h : i < 146722 then (if h : i < 146590 then checkRangeFast_sound ch2B_vst_chk_1518 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1519 (by omega) (by omega)) else (if h : i < 146841 then checkRangeFast_sound ch2B_vst_chk_1520 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1521 (by omega) (by omega)))
                    else
                      (if h : i < 147201 then (if h : i < 147062 then checkRangeFast_sound ch2B_vst_chk_1522 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1523 (by omega) (by omega)) else (if h : i < 147325 then checkRangeFast_sound ch2B_vst_chk_1524 (by omega) (by omega) else (if h : i < 147451 then checkRangeFast_sound ch2B_vst_chk_1525 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1526 (by omega) (by omega))))
                else
                  if h : i < 148647 then
                    if h : i < 148080 then
                      (if h : i < 147807 then (if h : i < 147687 then checkRangeFast_sound ch2B_vst_chk_1527 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1528 (by omega) (by omega)) else (if h : i < 147957 then checkRangeFast_sound ch2B_vst_chk_1529 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1530 (by omega) (by omega)))
                    else
                      (if h : i < 148327 then (if h : i < 148214 then checkRangeFast_sound ch2B_vst_chk_1531 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1532 (by omega) (by omega)) else (if h : i < 148428 then checkRangeFast_sound ch2B_vst_chk_1533 (by omega) (by omega) else (if h : i < 148531 then checkRangeFast_sound ch2B_vst_chk_1534 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1535 (by omega) (by omega))))
                  else
                    if h : i < 149148 then
                      (if h : i < 148886 then (if h : i < 148764 then checkRangeFast_sound ch2B_vst_chk_1536 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1537 (by omega) (by omega)) else (if h : i < 149020 then checkRangeFast_sound ch2B_vst_chk_1538 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1539 (by omega) (by omega)))
                    else
                      (if h : i < 149401 then (if h : i < 149277 then checkRangeFast_sound ch2B_vst_chk_1540 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1541 (by omega) (by omega)) else (if h : i < 149535 then checkRangeFast_sound ch2B_vst_chk_1542 (by omega) (by omega) else (if h : i < 149650 then checkRangeFast_sound ch2B_vst_chk_1543 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1544 (by omega) (by omega))))
          else
            if h : i < 158051 then
              if h : i < 153968 then
                if h : i < 151805 then
                  if h : i < 150749 then
                    (if h : i < 150257 then (if h : i < 150017 then (if h : i < 149876 then checkRangeFast_sound ch2B_vst_chk_1545 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1546 (by omega) (by omega)) else (if h : i < 150144 then checkRangeFast_sound ch2B_vst_chk_1547 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1548 (by omega) (by omega))) else (if h : i < 150512 then (if h : i < 150388 then checkRangeFast_sound ch2B_vst_chk_1549 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1550 (by omega) (by omega)) else (if h : i < 150641 then checkRangeFast_sound ch2B_vst_chk_1551 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1552 (by omega) (by omega))))
                  else
                    if h : i < 151200 then
                      (if h : i < 151004 then (if h : i < 150888 then checkRangeFast_sound ch2B_vst_chk_1553 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1554 (by omega) (by omega)) else (if h : i < 151104 then checkRangeFast_sound ch2B_vst_chk_1555 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1556 (by omega) (by omega)))
                    else
                      (if h : i < 151430 then (if h : i < 151314 then checkRangeFast_sound ch2B_vst_chk_1557 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1558 (by omega) (by omega)) else (if h : i < 151571 then checkRangeFast_sound ch2B_vst_chk_1559 (by omega) (by omega) else (if h : i < 151691 then checkRangeFast_sound ch2B_vst_chk_1560 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1561 (by omega) (by omega))))
                else
                  if h : i < 152904 then
                    if h : i < 152275 then
                      (if h : i < 152058 then (if h : i < 151918 then checkRangeFast_sound ch2B_vst_chk_1562 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1563 (by omega) (by omega)) else (if h : i < 152159 then checkRangeFast_sound ch2B_vst_chk_1564 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1565 (by omega) (by omega)))
                    else
                      (if h : i < 152512 then (if h : i < 152400 then checkRangeFast_sound ch2B_vst_chk_1566 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1567 (by omega) (by omega)) else (if h : i < 152661 then checkRangeFast_sound ch2B_vst_chk_1568 (by omega) (by omega) else (if h : i < 152786 then checkRangeFast_sound ch2B_vst_chk_1569 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1570 (by omega) (by omega))))
                  else
                    if h : i < 153403 then
                      (if h : i < 153152 then (if h : i < 153036 then checkRangeFast_sound ch2B_vst_chk_1571 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1572 (by omega) (by omega)) else (if h : i < 153283 then checkRangeFast_sound ch2B_vst_chk_1573 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1574 (by omega) (by omega)))
                    else
                      (if h : i < 153609 then (if h : i < 153481 then checkRangeFast_sound ch2B_vst_chk_1575 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1576 (by omega) (by omega)) else (if h : i < 153718 then checkRangeFast_sound ch2B_vst_chk_1577 (by omega) (by omega) else (if h : i < 153848 then checkRangeFast_sound ch2B_vst_chk_1578 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1579 (by omega) (by omega))))
              else
                if h : i < 156038 then
                  if h : i < 154954 then
                    (if h : i < 154476 then (if h : i < 154208 then (if h : i < 154083 then checkRangeFast_sound ch2B_vst_chk_1580 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1581 (by omega) (by omega)) else (if h : i < 154364 then checkRangeFast_sound ch2B_vst_chk_1582 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1583 (by omega) (by omega))) else (if h : i < 154703 then (if h : i < 154604 then checkRangeFast_sound ch2B_vst_chk_1584 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1585 (by omega) (by omega)) else (if h : i < 154827 then checkRangeFast_sound ch2B_vst_chk_1586 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1587 (by omega) (by omega))))
                  else
                    if h : i < 155422 then
                      (if h : i < 155185 then (if h : i < 155061 then checkRangeFast_sound ch2B_vst_chk_1588 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1589 (by omega) (by omega)) else (if h : i < 155296 then checkRangeFast_sound ch2B_vst_chk_1590 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1591 (by omega) (by omega)))
                    else
                      (if h : i < 155652 then (if h : i < 155542 then checkRangeFast_sound ch2B_vst_chk_1592 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1593 (by omega) (by omega)) else (if h : i < 155784 then checkRangeFast_sound ch2B_vst_chk_1594 (by omega) (by omega) else (if h : i < 155890 then checkRangeFast_sound ch2B_vst_chk_1595 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1596 (by omega) (by omega))))
                else
                  if h : i < 157075 then
                    if h : i < 156455 then
                      (if h : i < 156238 then (if h : i < 156138 then checkRangeFast_sound ch2B_vst_chk_1597 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1598 (by omega) (by omega)) else (if h : i < 156353 then checkRangeFast_sound ch2B_vst_chk_1599 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1600 (by omega) (by omega)))
                    else
                      (if h : i < 156706 then (if h : i < 156574 then checkRangeFast_sound ch2B_vst_chk_1601 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1602 (by omega) (by omega)) else (if h : i < 156820 then checkRangeFast_sound ch2B_vst_chk_1603 (by omega) (by omega) else (if h : i < 156930 then checkRangeFast_sound ch2B_vst_chk_1604 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1605 (by omega) (by omega))))
                  else
                    if h : i < 157458 then
                      (if h : i < 157239 then (if h : i < 157150 then checkRangeFast_sound ch2B_vst_chk_1606 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1607 (by omega) (by omega)) else (if h : i < 157346 then checkRangeFast_sound ch2B_vst_chk_1608 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1609 (by omega) (by omega)))
                    else
                      (if h : i < 157693 then (if h : i < 157573 then checkRangeFast_sound ch2B_vst_chk_1610 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1611 (by omega) (by omega)) else (if h : i < 157810 then checkRangeFast_sound ch2B_vst_chk_1612 (by omega) (by omega) else (if h : i < 157928 then checkRangeFast_sound ch2B_vst_chk_1613 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1614 (by omega) (by omega))))
            else
              if h : i < 162237 then
                if h : i < 160079 then
                  if h : i < 159034 then
                    (if h : i < 158518 then (if h : i < 158312 then (if h : i < 158186 then checkRangeFast_sound ch2B_vst_chk_1615 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1616 (by omega) (by omega)) else (if h : i < 158430 then checkRangeFast_sound ch2B_vst_chk_1617 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1618 (by omega) (by omega))) else (if h : i < 158737 then (if h : i < 158632 then checkRangeFast_sound ch2B_vst_chk_1619 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1620 (by omega) (by omega)) else (if h : i < 158887 then checkRangeFast_sound ch2B_vst_chk_1621 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1622 (by omega) (by omega))))
                  else
                    if h : i < 159489 then
                      (if h : i < 159274 then (if h : i < 159139 then checkRangeFast_sound ch2B_vst_chk_1623 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1624 (by omega) (by omega)) else (if h : i < 159384 then checkRangeFast_sound ch2B_vst_chk_1625 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1626 (by omega) (by omega)))
                    else
                      (if h : i < 159735 then (if h : i < 159620 then checkRangeFast_sound ch2B_vst_chk_1627 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1628 (by omega) (by omega)) else (if h : i < 159860 then checkRangeFast_sound ch2B_vst_chk_1629 (by omega) (by omega) else (if h : i < 159963 then checkRangeFast_sound ch2B_vst_chk_1630 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1631 (by omega) (by omega))))
                else
                  if h : i < 161164 then
                    if h : i < 160551 then
                      (if h : i < 160338 then (if h : i < 160216 then checkRangeFast_sound ch2B_vst_chk_1632 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1633 (by omega) (by omega)) else (if h : i < 160452 then checkRangeFast_sound ch2B_vst_chk_1634 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1635 (by omega) (by omega)))
                    else
                      (if h : i < 160785 then (if h : i < 160668 then checkRangeFast_sound ch2B_vst_chk_1636 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1637 (by omega) (by omega)) else (if h : i < 160899 then checkRangeFast_sound ch2B_vst_chk_1638 (by omega) (by omega) else (if h : i < 161028 then checkRangeFast_sound ch2B_vst_chk_1639 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1640 (by omega) (by omega))))
                  else
                    if h : i < 161629 then
                      (if h : i < 161418 then (if h : i < 161288 then checkRangeFast_sound ch2B_vst_chk_1641 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1642 (by omega) (by omega)) else (if h : i < 161525 then checkRangeFast_sound ch2B_vst_chk_1643 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1644 (by omega) (by omega)))
                    else
                      (if h : i < 161872 then (if h : i < 161739 then checkRangeFast_sound ch2B_vst_chk_1645 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1646 (by omega) (by omega)) else (if h : i < 161984 then checkRangeFast_sound ch2B_vst_chk_1647 (by omega) (by omega) else (if h : i < 162120 then checkRangeFast_sound ch2B_vst_chk_1648 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1649 (by omega) (by omega))))
              else
                if h : i < 164379 then
                  if h : i < 163293 then
                    if h : i < 162691 then
                      (if h : i < 162447 then (if h : i < 162338 then checkRangeFast_sound ch2B_vst_chk_1650 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1651 (by omega) (by omega)) else (if h : i < 162559 then checkRangeFast_sound ch2B_vst_chk_1652 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1653 (by omega) (by omega)))
                    else
                      (if h : i < 162892 then (if h : i < 162786 then checkRangeFast_sound ch2B_vst_chk_1654 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1655 (by omega) (by omega)) else (if h : i < 163031 then checkRangeFast_sound ch2B_vst_chk_1656 (by omega) (by omega) else (if h : i < 163165 then checkRangeFast_sound ch2B_vst_chk_1657 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1658 (by omega) (by omega))))
                  else
                    if h : i < 163780 then
                      (if h : i < 163540 then (if h : i < 163426 then checkRangeFast_sound ch2B_vst_chk_1659 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1660 (by omega) (by omega)) else (if h : i < 163664 then checkRangeFast_sound ch2B_vst_chk_1661 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1662 (by omega) (by omega)))
                    else
                      (if h : i < 164046 then (if h : i < 163923 then checkRangeFast_sound ch2B_vst_chk_1663 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1664 (by omega) (by omega)) else (if h : i < 164146 then checkRangeFast_sound ch2B_vst_chk_1665 (by omega) (by omega) else (if h : i < 164263 then checkRangeFast_sound ch2B_vst_chk_1666 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1667 (by omega) (by omega))))
                else
                  if h : i < 165552 then
                    if h : i < 164939 then
                      (if h : i < 164659 then (if h : i < 164527 then checkRangeFast_sound ch2B_vst_chk_1668 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1669 (by omega) (by omega)) else (if h : i < 164809 then checkRangeFast_sound ch2B_vst_chk_1670 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1671 (by omega) (by omega)))
                    else
                      (if h : i < 165198 then (if h : i < 165080 then checkRangeFast_sound ch2B_vst_chk_1672 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1673 (by omega) (by omega)) else (if h : i < 165308 then checkRangeFast_sound ch2B_vst_chk_1674 (by omega) (by omega) else (if h : i < 165429 then checkRangeFast_sound ch2B_vst_chk_1675 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1676 (by omega) (by omega))))
                  else
                    if h : i < 166019 then
                      (if h : i < 165762 then (if h : i < 165643 then checkRangeFast_sound ch2B_vst_chk_1677 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1678 (by omega) (by omega)) else (if h : i < 165870 then checkRangeFast_sound ch2B_vst_chk_1679 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1680 (by omega) (by omega)))
                    else
                      (if h : i < 166258 then (if h : i < 166135 then checkRangeFast_sound ch2B_vst_chk_1681 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1682 (by omega) (by omega)) else (if h : i < 166369 then checkRangeFast_sound ch2B_vst_chk_1683 (by omega) (by omega) else (if h : i < 166506 then checkRangeFast_sound ch2B_vst_chk_1684 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1685 (by omega) (by omega))))

private theorem ch2B_vst_all_3 : ∀ i, 166630 ≤ i → i < 230283 → (checkVStepAt ch2B_Ns ch2B_Nrcp ch2B_vecs ch2B_stepTbl ch2B_vStep) i = true := fun i hlo hi =>
        if h : i < 199206 then
          if h : i < 181625 then
            if h : i < 174069 then
              if h : i < 170829 then
                if h : i < 168832 then
                  if h : i < 167655 then
                    (if h : i < 167127 then (if h : i < 166874 then (if h : i < 166754 then checkRangeFast_sound ch2B_vst_chk_1686 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1687 (by omega) (by omega)) else (if h : i < 166990 then checkRangeFast_sound ch2B_vst_chk_1688 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1689 (by omega) (by omega))) else (if h : i < 167388 then (if h : i < 167257 then checkRangeFast_sound ch2B_vst_chk_1690 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1691 (by omega) (by omega)) else (if h : i < 167518 then checkRangeFast_sound ch2B_vst_chk_1692 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1693 (by omega) (by omega))))
                  else
                    if h : i < 168160 then
                      (if h : i < 167901 then (if h : i < 167794 then checkRangeFast_sound ch2B_vst_chk_1694 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1695 (by omega) (by omega)) else (if h : i < 168034 then checkRangeFast_sound ch2B_vst_chk_1696 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1697 (by omega) (by omega)))
                    else
                      (if h : i < 168425 then (if h : i < 168286 then checkRangeFast_sound ch2B_vst_chk_1698 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1699 (by omega) (by omega)) else (if h : i < 168554 then checkRangeFast_sound ch2B_vst_chk_1700 (by omega) (by omega) else (if h : i < 168704 then checkRangeFast_sound ch2B_vst_chk_1701 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1702 (by omega) (by omega))))
                else
                  if h : i < 169959 then
                    if h : i < 169314 then
                      (if h : i < 169091 then (if h : i < 168954 then checkRangeFast_sound ch2B_vst_chk_1703 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1704 (by omega) (by omega)) else (if h : i < 169199 then checkRangeFast_sound ch2B_vst_chk_1705 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1706 (by omega) (by omega)))
                    else
                      (if h : i < 169556 then (if h : i < 169443 then checkRangeFast_sound ch2B_vst_chk_1707 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1708 (by omega) (by omega)) else (if h : i < 169695 then checkRangeFast_sound ch2B_vst_chk_1709 (by omega) (by omega) else (if h : i < 169832 then checkRangeFast_sound ch2B_vst_chk_1710 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1711 (by omega) (by omega))))
                  else
                    if h : i < 170430 then
                      (if h : i < 170228 then (if h : i < 170095 then checkRangeFast_sound ch2B_vst_chk_1712 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1713 (by omega) (by omega)) else (if h : i < 170356 then checkRangeFast_sound ch2B_vst_chk_1714 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1715 (by omega) (by omega)))
                    else
                      (if h : i < 170577 then (if h : i < 170520 then checkRangeFast_sound ch2B_vst_chk_1716 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1717 (by omega) (by omega)) else (if h : i < 170674 then checkRangeFast_sound ch2B_vst_chk_1718 (by omega) (by omega) else (if h : i < 170749 then checkRangeFast_sound ch2B_vst_chk_1719 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1720 (by omega) (by omega))))
              else
                if h : i < 172259 then
                  if h : i < 171497 then
                    (if h : i < 171170 then (if h : i < 170993 then (if h : i < 170917 then checkRangeFast_sound ch2B_vst_chk_1721 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1722 (by omega) (by omega)) else (if h : i < 171072 then checkRangeFast_sound ch2B_vst_chk_1723 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1724 (by omega) (by omega))) else (if h : i < 171302 then (if h : i < 171258 then checkRangeFast_sound ch2B_vst_chk_1725 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1726 (by omega) (by omega)) else (if h : i < 171400 then checkRangeFast_sound ch2B_vst_chk_1727 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1728 (by omega) (by omega))))
                  else
                    if h : i < 171807 then
                      (if h : i < 171603 then (if h : i < 171558 then checkRangeFast_sound ch2B_vst_chk_1729 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1730 (by omega) (by omega)) else (if h : i < 171711 then checkRangeFast_sound ch2B_vst_chk_1731 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1732 (by omega) (by omega)))
                    else
                      (if h : i < 172006 then (if h : i < 171915 then checkRangeFast_sound ch2B_vst_chk_1733 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1734 (by omega) (by omega)) else (if h : i < 172077 then checkRangeFast_sound ch2B_vst_chk_1735 (by omega) (by omega) else (if h : i < 172145 then checkRangeFast_sound ch2B_vst_chk_1736 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1737 (by omega) (by omega))))
                else
                  if h : i < 173172 then
                    if h : i < 172657 then
                      (if h : i < 172464 then (if h : i < 172359 then checkRangeFast_sound ch2B_vst_chk_1738 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1739 (by omega) (by omega)) else (if h : i < 172562 then checkRangeFast_sound ch2B_vst_chk_1740 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1741 (by omega) (by omega)))
                    else
                      (if h : i < 172822 then (if h : i < 172729 then checkRangeFast_sound ch2B_vst_chk_1742 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1743 (by omega) (by omega)) else (if h : i < 172952 then checkRangeFast_sound ch2B_vst_chk_1744 (by omega) (by omega) else (if h : i < 173067 then checkRangeFast_sound ch2B_vst_chk_1745 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1746 (by omega) (by omega))))
                  else
                    if h : i < 173544 then
                      (if h : i < 173365 then (if h : i < 173272 then checkRangeFast_sound ch2B_vst_chk_1747 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1748 (by omega) (by omega)) else (if h : i < 173445 then checkRangeFast_sound ch2B_vst_chk_1749 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1750 (by omega) (by omega)))
                    else
                      (if h : i < 173719 then (if h : i < 173615 then checkRangeFast_sound ch2B_vst_chk_1751 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1752 (by omega) (by omega)) else (if h : i < 173846 then checkRangeFast_sound ch2B_vst_chk_1753 (by omega) (by omega) else (if h : i < 173969 then checkRangeFast_sound ch2B_vst_chk_1754 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1755 (by omega) (by omega))))
            else
              if h : i < 177673 then
                if h : i < 175833 then
                  if h : i < 174887 then
                    (if h : i < 174509 then (if h : i < 174291 then (if h : i < 174187 then checkRangeFast_sound ch2B_vst_chk_1756 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1757 (by omega) (by omega)) else (if h : i < 174414 then checkRangeFast_sound ch2B_vst_chk_1758 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1759 (by omega) (by omega))) else (if h : i < 174690 then (if h : i < 174610 then checkRangeFast_sound ch2B_vst_chk_1760 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1761 (by omega) (by omega)) else (if h : i < 174763 then checkRangeFast_sound ch2B_vst_chk_1762 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1763 (by omega) (by omega))))
                  else
                    if h : i < 175331 then
                      (if h : i < 175122 then (if h : i < 175020 then checkRangeFast_sound ch2B_vst_chk_1764 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1765 (by omega) (by omega)) else (if h : i < 175232 then checkRangeFast_sound ch2B_vst_chk_1766 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1767 (by omega) (by omega)))
                    else
                      (if h : i < 175541 then (if h : i < 175440 then checkRangeFast_sound ch2B_vst_chk_1768 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1769 (by omega) (by omega)) else (if h : i < 175644 then checkRangeFast_sound ch2B_vst_chk_1770 (by omega) (by omega) else (if h : i < 175742 then checkRangeFast_sound ch2B_vst_chk_1771 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1772 (by omega) (by omega))))
                else
                  if h : i < 176793 then
                    if h : i < 176251 then
                      (if h : i < 176034 then (if h : i < 175932 then checkRangeFast_sound ch2B_vst_chk_1773 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1774 (by omega) (by omega)) else (if h : i < 176129 then checkRangeFast_sound ch2B_vst_chk_1775 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1776 (by omega) (by omega)))
                    else
                      (if h : i < 176489 then (if h : i < 176369 then checkRangeFast_sound ch2B_vst_chk_1777 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1778 (by omega) (by omega)) else (if h : i < 176598 then checkRangeFast_sound ch2B_vst_chk_1779 (by omega) (by omega) else (if h : i < 176698 then checkRangeFast_sound ch2B_vst_chk_1780 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1781 (by omega) (by omega))))
                  else
                    if h : i < 177200 then
                      (if h : i < 176985 then (if h : i < 176883 then checkRangeFast_sound ch2B_vst_chk_1782 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1783 (by omega) (by omega)) else (if h : i < 177105 then checkRangeFast_sound ch2B_vst_chk_1784 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1785 (by omega) (by omega)))
                    else
                      (if h : i < 177402 then (if h : i < 177308 then checkRangeFast_sound ch2B_vst_chk_1786 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1787 (by omega) (by omega)) else (if h : i < 177467 then checkRangeFast_sound ch2B_vst_chk_1788 (by omega) (by omega) else (if h : i < 177548 then checkRangeFast_sound ch2B_vst_chk_1789 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1790 (by omega) (by omega))))
              else
                if h : i < 179519 then
                  if h : i < 178570 then
                    (if h : i < 178134 then (if h : i < 177891 then (if h : i < 177791 then checkRangeFast_sound ch2B_vst_chk_1791 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1792 (by omega) (by omega)) else (if h : i < 178012 then checkRangeFast_sound ch2B_vst_chk_1793 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1794 (by omega) (by omega))) else (if h : i < 178312 then (if h : i < 178229 then checkRangeFast_sound ch2B_vst_chk_1795 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1796 (by omega) (by omega)) else (if h : i < 178445 then checkRangeFast_sound ch2B_vst_chk_1797 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1798 (by omega) (by omega))))
                  else
                    if h : i < 179002 then
                      (if h : i < 178788 then (if h : i < 178687 then checkRangeFast_sound ch2B_vst_chk_1799 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1800 (by omega) (by omega)) else (if h : i < 178893 then checkRangeFast_sound ch2B_vst_chk_1801 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1802 (by omega) (by omega)))
                    else
                      (if h : i < 179173 then (if h : i < 179070 then checkRangeFast_sound ch2B_vst_chk_1803 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1804 (by omega) (by omega)) else (if h : i < 179286 then checkRangeFast_sound ch2B_vst_chk_1805 (by omega) (by omega) else (if h : i < 179401 then checkRangeFast_sound ch2B_vst_chk_1806 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1807 (by omega) (by omega))))
                else
                  if h : i < 180576 then
                    if h : i < 179940 then
                      (if h : i < 179731 then (if h : i < 179643 then checkRangeFast_sound ch2B_vst_chk_1808 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1809 (by omega) (by omega)) else (if h : i < 179830 then checkRangeFast_sound ch2B_vst_chk_1810 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1811 (by omega) (by omega)))
                    else
                      (if h : i < 180212 then (if h : i < 180067 then checkRangeFast_sound ch2B_vst_chk_1812 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1813 (by omega) (by omega)) else (if h : i < 180316 then checkRangeFast_sound ch2B_vst_chk_1814 (by omega) (by omega) else (if h : i < 180437 then checkRangeFast_sound ch2B_vst_chk_1815 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1816 (by omega) (by omega))))
                  else
                    if h : i < 181028 then
                      (if h : i < 180813 then (if h : i < 180707 then checkRangeFast_sound ch2B_vst_chk_1817 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1818 (by omega) (by omega)) else (if h : i < 180927 then checkRangeFast_sound ch2B_vst_chk_1819 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1820 (by omega) (by omega)))
                    else
                      (if h : i < 181285 then (if h : i < 181154 then checkRangeFast_sound ch2B_vst_chk_1821 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1822 (by omega) (by omega)) else (if h : i < 181402 then checkRangeFast_sound ch2B_vst_chk_1823 (by omega) (by omega) else (if h : i < 181505 then checkRangeFast_sound ch2B_vst_chk_1824 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1825 (by omega) (by omega))))
          else
            if h : i < 190394 then
              if h : i < 185821 then
                if h : i < 183659 then
                  if h : i < 182660 then
                    (if h : i < 182113 then (if h : i < 181860 then (if h : i < 181734 then checkRangeFast_sound ch2B_vst_chk_1826 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1827 (by omega) (by omega)) else (if h : i < 181987 then checkRangeFast_sound ch2B_vst_chk_1828 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1829 (by omega) (by omega))) else (if h : i < 182401 then (if h : i < 182256 then checkRangeFast_sound ch2B_vst_chk_1830 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1831 (by omega) (by omega)) else (if h : i < 182528 then checkRangeFast_sound ch2B_vst_chk_1832 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1833 (by omega) (by omega))))
                  else
                    if h : i < 183062 then
                      (if h : i < 182880 then (if h : i < 182777 then checkRangeFast_sound ch2B_vst_chk_1834 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1835 (by omega) (by omega)) else (if h : i < 182951 then checkRangeFast_sound ch2B_vst_chk_1836 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1837 (by omega) (by omega)))
                    else
                      (if h : i < 183281 then (if h : i < 183154 then checkRangeFast_sound ch2B_vst_chk_1838 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1839 (by omega) (by omega)) else (if h : i < 183418 then checkRangeFast_sound ch2B_vst_chk_1840 (by omega) (by omega) else (if h : i < 183540 then checkRangeFast_sound ch2B_vst_chk_1841 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1842 (by omega) (by omega))))
                else
                  if h : i < 184850 then
                    if h : i < 184174 then
                      (if h : i < 183932 then (if h : i < 183796 then checkRangeFast_sound ch2B_vst_chk_1843 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1844 (by omega) (by omega)) else (if h : i < 184049 then checkRangeFast_sound ch2B_vst_chk_1845 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1846 (by omega) (by omega)))
                    else
                      (if h : i < 184457 then (if h : i < 184293 then checkRangeFast_sound ch2B_vst_chk_1847 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1848 (by omega) (by omega)) else (if h : i < 184583 then checkRangeFast_sound ch2B_vst_chk_1849 (by omega) (by omega) else (if h : i < 184724 then checkRangeFast_sound ch2B_vst_chk_1850 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1851 (by omega) (by omega))))
                  else
                    if h : i < 185199 then
                      (if h : i < 185048 then (if h : i < 184976 then checkRangeFast_sound ch2B_vst_chk_1852 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1853 (by omega) (by omega)) else (if h : i < 185122 then checkRangeFast_sound ch2B_vst_chk_1854 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1855 (by omega) (by omega)))
                    else
                      (if h : i < 185441 then (if h : i < 185312 then checkRangeFast_sound ch2B_vst_chk_1856 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1857 (by omega) (by omega)) else (if h : i < 185576 then checkRangeFast_sound ch2B_vst_chk_1858 (by omega) (by omega) else (if h : i < 185700 then checkRangeFast_sound ch2B_vst_chk_1859 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1860 (by omega) (by omega))))
              else
                if h : i < 188069 then
                  if h : i < 186905 then
                    (if h : i < 186357 then (if h : i < 186098 then (if h : i < 185956 then checkRangeFast_sound ch2B_vst_chk_1861 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1862 (by omega) (by omega)) else (if h : i < 186211 then checkRangeFast_sound ch2B_vst_chk_1863 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1864 (by omega) (by omega))) else (if h : i < 186631 then (if h : i < 186495 then checkRangeFast_sound ch2B_vst_chk_1865 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1866 (by omega) (by omega)) else (if h : i < 186759 then checkRangeFast_sound ch2B_vst_chk_1867 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1868 (by omega) (by omega))))
                  else
                    if h : i < 187453 then
                      (if h : i < 187176 then (if h : i < 187033 then checkRangeFast_sound ch2B_vst_chk_1869 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1870 (by omega) (by omega)) else (if h : i < 187309 then checkRangeFast_sound ch2B_vst_chk_1871 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1872 (by omega) (by omega)))
                    else
                      (if h : i < 187679 then (if h : i < 187575 then checkRangeFast_sound ch2B_vst_chk_1873 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1874 (by omega) (by omega)) else (if h : i < 187809 then checkRangeFast_sound ch2B_vst_chk_1875 (by omega) (by omega) else (if h : i < 187937 then checkRangeFast_sound ch2B_vst_chk_1876 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1877 (by omega) (by omega))))
                else
                  if h : i < 189266 then
                    if h : i < 188588 then
                      (if h : i < 188321 then (if h : i < 188199 then checkRangeFast_sound ch2B_vst_chk_1878 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1879 (by omega) (by omega)) else (if h : i < 188449 then checkRangeFast_sound ch2B_vst_chk_1880 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1881 (by omega) (by omega)))
                    else
                      (if h : i < 188863 then (if h : i < 188736 then checkRangeFast_sound ch2B_vst_chk_1882 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1883 (by omega) (by omega)) else (if h : i < 188999 then checkRangeFast_sound ch2B_vst_chk_1884 (by omega) (by omega) else (if h : i < 189136 then checkRangeFast_sound ch2B_vst_chk_1885 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1886 (by omega) (by omega))))
                  else
                    if h : i < 189785 then
                      (if h : i < 189534 then (if h : i < 189403 then checkRangeFast_sound ch2B_vst_chk_1887 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1888 (by omega) (by omega)) else (if h : i < 189663 then checkRangeFast_sound ch2B_vst_chk_1889 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1890 (by omega) (by omega)))
                    else
                      (if h : i < 190019 then (if h : i < 189905 then checkRangeFast_sound ch2B_vst_chk_1891 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1892 (by omega) (by omega)) else (if h : i < 190145 then checkRangeFast_sound ch2B_vst_chk_1893 (by omega) (by omega) else (if h : i < 190269 then checkRangeFast_sound ch2B_vst_chk_1894 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1895 (by omega) (by omega))))
            else
              if h : i < 194701 then
                if h : i < 192529 then
                  if h : i < 191420 then
                    (if h : i < 190914 then (if h : i < 190638 then (if h : i < 190518 then checkRangeFast_sound ch2B_vst_chk_1896 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1897 (by omega) (by omega)) else (if h : i < 190775 then checkRangeFast_sound ch2B_vst_chk_1898 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1899 (by omega) (by omega))) else (if h : i < 191183 then (if h : i < 191047 then checkRangeFast_sound ch2B_vst_chk_1900 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1901 (by omega) (by omega)) else (if h : i < 191301 then checkRangeFast_sound ch2B_vst_chk_1902 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1903 (by omega) (by omega))))
                  else
                    if h : i < 191953 then
                      (if h : i < 191684 then (if h : i < 191552 then checkRangeFast_sound ch2B_vst_chk_1904 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1905 (by omega) (by omega)) else (if h : i < 191824 then checkRangeFast_sound ch2B_vst_chk_1906 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1907 (by omega) (by omega)))
                    else
                      (if h : i < 192206 then (if h : i < 192093 then checkRangeFast_sound ch2B_vst_chk_1908 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1909 (by omega) (by omega)) else (if h : i < 192322 then checkRangeFast_sound ch2B_vst_chk_1910 (by omega) (by omega) else (if h : i < 192435 then checkRangeFast_sound ch2B_vst_chk_1911 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1912 (by omega) (by omega))))
                else
                  if h : i < 193595 then
                    if h : i < 193042 then
                      (if h : i < 192792 then (if h : i < 192663 then checkRangeFast_sound ch2B_vst_chk_1913 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1914 (by omega) (by omega)) else (if h : i < 192933 then checkRangeFast_sound ch2B_vst_chk_1915 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1916 (by omega) (by omega)))
                    else
                      (if h : i < 193255 then (if h : i < 193165 then checkRangeFast_sound ch2B_vst_chk_1917 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1918 (by omega) (by omega)) else (if h : i < 193370 then checkRangeFast_sound ch2B_vst_chk_1919 (by omega) (by omega) else (if h : i < 193469 then checkRangeFast_sound ch2B_vst_chk_1920 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1921 (by omega) (by omega))))
                  else
                    if h : i < 194060 then
                      (if h : i < 193837 then (if h : i < 193722 then checkRangeFast_sound ch2B_vst_chk_1922 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1923 (by omega) (by omega)) else (if h : i < 193965 then checkRangeFast_sound ch2B_vst_chk_1924 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1925 (by omega) (by omega)))
                    else
                      (if h : i < 194338 then (if h : i < 194207 then checkRangeFast_sound ch2B_vst_chk_1926 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1927 (by omega) (by omega)) else (if h : i < 194452 then checkRangeFast_sound ch2B_vst_chk_1928 (by omega) (by omega) else (if h : i < 194567 then checkRangeFast_sound ch2B_vst_chk_1929 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1930 (by omega) (by omega))))
              else
                if h : i < 196958 then
                  if h : i < 195833 then
                    if h : i < 195196 then
                      (if h : i < 194944 then (if h : i < 194821 then checkRangeFast_sound ch2B_vst_chk_1931 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1932 (by omega) (by omega)) else (if h : i < 195074 then checkRangeFast_sound ch2B_vst_chk_1933 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1934 (by omega) (by omega)))
                    else
                      (if h : i < 195439 then (if h : i < 195335 then checkRangeFast_sound ch2B_vst_chk_1935 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1936 (by omega) (by omega)) else (if h : i < 195579 then checkRangeFast_sound ch2B_vst_chk_1937 (by omega) (by omega) else (if h : i < 195714 then checkRangeFast_sound ch2B_vst_chk_1938 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1939 (by omega) (by omega))))
                  else
                    if h : i < 196329 then
                      (if h : i < 196072 then (if h : i < 195955 then checkRangeFast_sound ch2B_vst_chk_1940 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1941 (by omega) (by omega)) else (if h : i < 196224 then checkRangeFast_sound ch2B_vst_chk_1942 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1943 (by omega) (by omega)))
                    else
                      (if h : i < 196583 then (if h : i < 196475 then checkRangeFast_sound ch2B_vst_chk_1944 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1945 (by omega) (by omega)) else (if h : i < 196712 then checkRangeFast_sound ch2B_vst_chk_1946 (by omega) (by omega) else (if h : i < 196840 then checkRangeFast_sound ch2B_vst_chk_1947 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1948 (by omega) (by omega))))
                else
                  if h : i < 198058 then
                    if h : i < 197417 then
                      (if h : i < 197197 then (if h : i < 197074 then checkRangeFast_sound ch2B_vst_chk_1949 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1950 (by omega) (by omega)) else (if h : i < 197294 then checkRangeFast_sound ch2B_vst_chk_1951 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1952 (by omega) (by omega)))
                    else
                      (if h : i < 197649 then (if h : i < 197537 then checkRangeFast_sound ch2B_vst_chk_1953 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1954 (by omega) (by omega)) else (if h : i < 197794 then checkRangeFast_sound ch2B_vst_chk_1955 (by omega) (by omega) else (if h : i < 197926 then checkRangeFast_sound ch2B_vst_chk_1956 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1957 (by omega) (by omega))))
                  else
                    if h : i < 198576 then
                      (if h : i < 198318 then (if h : i < 198183 then checkRangeFast_sound ch2B_vst_chk_1958 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1959 (by omega) (by omega)) else (if h : i < 198426 then checkRangeFast_sound ch2B_vst_chk_1960 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1961 (by omega) (by omega)))
                    else
                      (if h : i < 198823 then (if h : i < 198697 then checkRangeFast_sound ch2B_vst_chk_1962 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1963 (by omega) (by omega)) else (if h : i < 198957 then checkRangeFast_sound ch2B_vst_chk_1964 (by omega) (by omega) else (if h : i < 199094 then checkRangeFast_sound ch2B_vst_chk_1965 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1966 (by omega) (by omega))))
        else
          if h : i < 214424 then
            if h : i < 207408 then
              if h : i < 203497 then
                if h : i < 201265 then
                  if h : i < 200209 then
                    (if h : i < 199707 then (if h : i < 199463 then (if h : i < 199331 then checkRangeFast_sound ch2B_vst_chk_1967 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1968 (by omega) (by omega)) else (if h : i < 199583 then checkRangeFast_sound ch2B_vst_chk_1969 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1970 (by omega) (by omega))) else (if h : i < 199974 then (if h : i < 199838 then checkRangeFast_sound ch2B_vst_chk_1971 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1972 (by omega) (by omega)) else (if h : i < 200087 then checkRangeFast_sound ch2B_vst_chk_1973 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1974 (by omega) (by omega))))
                  else
                    if h : i < 200698 then
                      (if h : i < 200449 then (if h : i < 200347 then checkRangeFast_sound ch2B_vst_chk_1975 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1976 (by omega) (by omega)) else (if h : i < 200571 then checkRangeFast_sound ch2B_vst_chk_1977 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1978 (by omega) (by omega)))
                    else
                      (if h : i < 200911 then (if h : i < 200797 then checkRangeFast_sound ch2B_vst_chk_1979 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1980 (by omega) (by omega)) else (if h : i < 201017 then checkRangeFast_sound ch2B_vst_chk_1981 (by omega) (by omega) else (if h : i < 201138 then checkRangeFast_sound ch2B_vst_chk_1982 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1983 (by omega) (by omega))))
                else
                  if h : i < 202400 then
                    if h : i < 201775 then
                      (if h : i < 201509 then (if h : i < 201365 then checkRangeFast_sound ch2B_vst_chk_1984 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1985 (by omega) (by omega)) else (if h : i < 201651 then checkRangeFast_sound ch2B_vst_chk_1986 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1987 (by omega) (by omega)))
                    else
                      (if h : i < 202015 then (if h : i < 201917 then checkRangeFast_sound ch2B_vst_chk_1988 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1989 (by omega) (by omega)) else (if h : i < 202157 then checkRangeFast_sound ch2B_vst_chk_1990 (by omega) (by omega) else (if h : i < 202303 then checkRangeFast_sound ch2B_vst_chk_1991 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1992 (by omega) (by omega))))
                  else
                    if h : i < 202878 then
                      (if h : i < 202634 then (if h : i < 202520 then checkRangeFast_sound ch2B_vst_chk_1993 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1994 (by omega) (by omega)) else (if h : i < 202758 then checkRangeFast_sound ch2B_vst_chk_1995 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1996 (by omega) (by omega)))
                    else
                      (if h : i < 203131 then (if h : i < 203014 then checkRangeFast_sound ch2B_vst_chk_1997 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_1998 (by omega) (by omega)) else (if h : i < 203264 then checkRangeFast_sound ch2B_vst_chk_1999 (by omega) (by omega) else (if h : i < 203373 then checkRangeFast_sound ch2B_vst_chk_2000 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2001 (by omega) (by omega))))
              else
                if h : i < 205499 then
                  if h : i < 204422 then
                    (if h : i < 203964 then (if h : i < 203704 then (if h : i < 203592 then checkRangeFast_sound ch2B_vst_chk_2002 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2003 (by omega) (by omega)) else (if h : i < 203843 then checkRangeFast_sound ch2B_vst_chk_2004 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2005 (by omega) (by omega))) else (if h : i < 204218 then (if h : i < 204110 then checkRangeFast_sound ch2B_vst_chk_2006 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2007 (by omega) (by omega)) else (if h : i < 204330 then checkRangeFast_sound ch2B_vst_chk_2008 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2009 (by omega) (by omega))))
                  else
                    if h : i < 204894 then
                      (if h : i < 204646 then (if h : i < 204536 then checkRangeFast_sound ch2B_vst_chk_2010 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2011 (by omega) (by omega)) else (if h : i < 204763 then checkRangeFast_sound ch2B_vst_chk_2012 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2013 (by omega) (by omega)))
                    else
                      (if h : i < 205122 then (if h : i < 205013 then checkRangeFast_sound ch2B_vst_chk_2014 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2015 (by omega) (by omega)) else (if h : i < 205239 then checkRangeFast_sound ch2B_vst_chk_2016 (by omega) (by omega) else (if h : i < 205370 then checkRangeFast_sound ch2B_vst_chk_2017 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2018 (by omega) (by omega))))
                else
                  if h : i < 206676 then
                    if h : i < 205995 then
                      (if h : i < 205735 then (if h : i < 205607 then checkRangeFast_sound ch2B_vst_chk_2019 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2020 (by omega) (by omega)) else (if h : i < 205863 then checkRangeFast_sound ch2B_vst_chk_2021 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2022 (by omega) (by omega)))
                    else
                      (if h : i < 206266 then (if h : i < 206137 then checkRangeFast_sound ch2B_vst_chk_2023 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2024 (by omega) (by omega)) else (if h : i < 206394 then checkRangeFast_sound ch2B_vst_chk_2025 (by omega) (by omega) else (if h : i < 206537 then checkRangeFast_sound ch2B_vst_chk_2026 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2027 (by omega) (by omega))))
                  else
                    if h : i < 206980 then
                      (if h : i < 206821 then (if h : i < 206750 then checkRangeFast_sound ch2B_vst_chk_2028 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2029 (by omega) (by omega)) else (if h : i < 206905 then checkRangeFast_sound ch2B_vst_chk_2030 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2031 (by omega) (by omega)))
                    else
                      (if h : i < 207163 then (if h : i < 207065 then checkRangeFast_sound ch2B_vst_chk_2032 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2033 (by omega) (by omega)) else (if h : i < 207232 then checkRangeFast_sound ch2B_vst_chk_2034 (by omega) (by omega) else (if h : i < 207339 then checkRangeFast_sound ch2B_vst_chk_2035 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2036 (by omega) (by omega))))
            else
              if h : i < 210815 then
                if h : i < 209028 then
                  if h : i < 208149 then
                    (if h : i < 207774 then (if h : i < 207573 then (if h : i < 207477 then checkRangeFast_sound ch2B_vst_chk_2037 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2038 (by omega) (by omega)) else (if h : i < 207689 then checkRangeFast_sound ch2B_vst_chk_2039 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2040 (by omega) (by omega))) else (if h : i < 207951 then (if h : i < 207858 then checkRangeFast_sound ch2B_vst_chk_2041 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2042 (by omega) (by omega)) else (if h : i < 208058 then checkRangeFast_sound ch2B_vst_chk_2043 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2044 (by omega) (by omega))))
                  else
                    if h : i < 208552 then
                      (if h : i < 208338 then (if h : i < 208235 then checkRangeFast_sound ch2B_vst_chk_2045 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2046 (by omega) (by omega)) else (if h : i < 208447 then checkRangeFast_sound ch2B_vst_chk_2047 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2048 (by omega) (by omega)))
                    else
                      (if h : i < 208708 then (if h : i < 208650 then checkRangeFast_sound ch2B_vst_chk_2049 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2050 (by omega) (by omega)) else (if h : i < 208802 then checkRangeFast_sound ch2B_vst_chk_2051 (by omega) (by omega) else (if h : i < 208918 then checkRangeFast_sound ch2B_vst_chk_2052 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2053 (by omega) (by omega))))
                else
                  if h : i < 209926 then
                    if h : i < 209403 then
                      (if h : i < 209225 then (if h : i < 209132 then checkRangeFast_sound ch2B_vst_chk_2054 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2055 (by omega) (by omega)) else (if h : i < 209327 then checkRangeFast_sound ch2B_vst_chk_2056 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2057 (by omega) (by omega)))
                    else
                      (if h : i < 209615 then (if h : i < 209504 then checkRangeFast_sound ch2B_vst_chk_2058 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2059 (by omega) (by omega)) else (if h : i < 209731 then checkRangeFast_sound ch2B_vst_chk_2060 (by omega) (by omega) else (if h : i < 209831 then checkRangeFast_sound ch2B_vst_chk_2061 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2062 (by omega) (by omega))))
                  else
                    if h : i < 210257 then
                      (if h : i < 210088 then (if h : i < 210016 then checkRangeFast_sound ch2B_vst_chk_2063 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2064 (by omega) (by omega)) else (if h : i < 210160 then checkRangeFast_sound ch2B_vst_chk_2065 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2066 (by omega) (by omega)))
                    else
                      (if h : i < 210497 then (if h : i < 210374 then checkRangeFast_sound ch2B_vst_chk_2067 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2068 (by omega) (by omega)) else (if h : i < 210617 then checkRangeFast_sound ch2B_vst_chk_2069 (by omega) (by omega) else (if h : i < 210711 then checkRangeFast_sound ch2B_vst_chk_2070 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2071 (by omega) (by omega))))
              else
                if h : i < 212512 then
                  if h : i < 211596 then
                    (if h : i < 211196 then (if h : i < 210998 then (if h : i < 210919 then checkRangeFast_sound ch2B_vst_chk_2072 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2073 (by omega) (by omega)) else (if h : i < 211103 then checkRangeFast_sound ch2B_vst_chk_2074 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2075 (by omega) (by omega))) else (if h : i < 211373 then (if h : i < 211299 then checkRangeFast_sound ch2B_vst_chk_2076 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2077 (by omega) (by omega)) else (if h : i < 211493 then checkRangeFast_sound ch2B_vst_chk_2078 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2079 (by omega) (by omega))))
                  else
                    if h : i < 212012 then
                      (if h : i < 211789 then (if h : i < 211687 then checkRangeFast_sound ch2B_vst_chk_2080 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2081 (by omega) (by omega)) else (if h : i < 211901 then checkRangeFast_sound ch2B_vst_chk_2082 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2083 (by omega) (by omega)))
                    else
                      (if h : i < 212226 then (if h : i < 212134 then checkRangeFast_sound ch2B_vst_chk_2084 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2085 (by omega) (by omega)) else (if h : i < 212307 then checkRangeFast_sound ch2B_vst_chk_2086 (by omega) (by omega) else (if h : i < 212419 then checkRangeFast_sound ch2B_vst_chk_2087 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2088 (by omega) (by omega))))
                else
                  if h : i < 213483 then
                    if h : i < 212921 then
                      (if h : i < 212725 then (if h : i < 212614 then checkRangeFast_sound ch2B_vst_chk_2089 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2090 (by omega) (by omega)) else (if h : i < 212820 then checkRangeFast_sound ch2B_vst_chk_2091 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2092 (by omega) (by omega)))
                    else
                      (if h : i < 213142 then (if h : i < 213030 then checkRangeFast_sound ch2B_vst_chk_2093 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2094 (by omega) (by omega)) else (if h : i < 213269 then checkRangeFast_sound ch2B_vst_chk_2095 (by omega) (by omega) else (if h : i < 213382 then checkRangeFast_sound ch2B_vst_chk_2096 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2097 (by omega) (by omega))))
                  else
                    if h : i < 213888 then
                      (if h : i < 213664 then (if h : i < 213567 then checkRangeFast_sound ch2B_vst_chk_2098 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2099 (by omega) (by omega)) else (if h : i < 213788 then checkRangeFast_sound ch2B_vst_chk_2100 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2101 (by omega) (by omega)))
                    else
                      (if h : i < 214111 then (if h : i < 214006 then checkRangeFast_sound ch2B_vst_chk_2102 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2103 (by omega) (by omega)) else (if h : i < 214210 then checkRangeFast_sound ch2B_vst_chk_2104 (by omega) (by omega) else (if h : i < 214310 then checkRangeFast_sound ch2B_vst_chk_2105 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2106 (by omega) (by omega))))
          else
            if h : i < 222037 then
              if h : i < 218216 then
                if h : i < 216298 then
                  if h : i < 215268 then
                    (if h : i < 214886 then (if h : i < 214659 then (if h : i < 214528 then checkRangeFast_sound ch2B_vst_chk_2107 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2108 (by omega) (by omega)) else (if h : i < 214770 then checkRangeFast_sound ch2B_vst_chk_2109 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2110 (by omega) (by omega))) else (if h : i < 215052 then (if h : i < 214974 then checkRangeFast_sound ch2B_vst_chk_2111 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2112 (by omega) (by omega)) else (if h : i < 215154 then checkRangeFast_sound ch2B_vst_chk_2113 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2114 (by omega) (by omega))))
                  else
                    if h : i < 215723 then
                      (if h : i < 215507 then (if h : i < 215380 then checkRangeFast_sound ch2B_vst_chk_2115 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2116 (by omega) (by omega)) else (if h : i < 215609 then checkRangeFast_sound ch2B_vst_chk_2117 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2118 (by omega) (by omega)))
                    else
                      (if h : i < 215946 then (if h : i < 215825 then checkRangeFast_sound ch2B_vst_chk_2119 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2120 (by omega) (by omega)) else (if h : i < 216073 then checkRangeFast_sound ch2B_vst_chk_2121 (by omega) (by omega) else (if h : i < 216182 then checkRangeFast_sound ch2B_vst_chk_2122 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2123 (by omega) (by omega))))
                else
                  if h : i < 217223 then
                    if h : i < 216714 then
                      (if h : i < 216523 then (if h : i < 216411 then checkRangeFast_sound ch2B_vst_chk_2124 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2125 (by omega) (by omega)) else (if h : i < 216621 then checkRangeFast_sound ch2B_vst_chk_2126 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2127 (by omega) (by omega)))
                    else
                      (if h : i < 216869 then (if h : i < 216781 then checkRangeFast_sound ch2B_vst_chk_2128 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2129 (by omega) (by omega)) else (if h : i < 216983 then checkRangeFast_sound ch2B_vst_chk_2130 (by omega) (by omega) else (if h : i < 217102 then checkRangeFast_sound ch2B_vst_chk_2131 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2132 (by omega) (by omega))))
                  else
                    if h : i < 217673 then
                      (if h : i < 217441 then (if h : i < 217337 then checkRangeFast_sound ch2B_vst_chk_2133 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2134 (by omega) (by omega)) else (if h : i < 217557 then checkRangeFast_sound ch2B_vst_chk_2135 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2136 (by omega) (by omega)))
                    else
                      (if h : i < 217897 then (if h : i < 217780 then checkRangeFast_sound ch2B_vst_chk_2137 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2138 (by omega) (by omega)) else (if h : i < 217984 then checkRangeFast_sound ch2B_vst_chk_2139 (by omega) (by omega) else (if h : i < 218105 then checkRangeFast_sound ch2B_vst_chk_2140 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2141 (by omega) (by omega))))
              else
                if h : i < 220105 then
                  if h : i < 219080 then
                    (if h : i < 218640 then (if h : i < 218449 then (if h : i < 218328 then checkRangeFast_sound ch2B_vst_chk_2142 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2143 (by omega) (by omega)) else (if h : i < 218547 then checkRangeFast_sound ch2B_vst_chk_2144 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2145 (by omega) (by omega))) else (if h : i < 218832 then (if h : i < 218704 then checkRangeFast_sound ch2B_vst_chk_2146 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2147 (by omega) (by omega)) else (if h : i < 218958 then checkRangeFast_sound ch2B_vst_chk_2148 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2149 (by omega) (by omega))))
                  else
                    if h : i < 219545 then
                      (if h : i < 219313 then (if h : i < 219201 then checkRangeFast_sound ch2B_vst_chk_2150 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2151 (by omega) (by omega)) else (if h : i < 219444 then checkRangeFast_sound ch2B_vst_chk_2152 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2153 (by omega) (by omega)))
                    else
                      (if h : i < 219762 then (if h : i < 219666 then checkRangeFast_sound ch2B_vst_chk_2154 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2155 (by omega) (by omega)) else (if h : i < 219889 then checkRangeFast_sound ch2B_vst_chk_2156 (by omega) (by omega) else (if h : i < 219994 then checkRangeFast_sound ch2B_vst_chk_2157 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2158 (by omega) (by omega))))
                else
                  if h : i < 221042 then
                    if h : i < 220538 then
                      (if h : i < 220328 then (if h : i < 220206 then checkRangeFast_sound ch2B_vst_chk_2159 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2160 (by omega) (by omega)) else (if h : i < 220445 then checkRangeFast_sound ch2B_vst_chk_2161 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2162 (by omega) (by omega)))
                    else
                      (if h : i < 220730 then (if h : i < 220640 then checkRangeFast_sound ch2B_vst_chk_2163 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2164 (by omega) (by omega)) else (if h : i < 220792 then checkRangeFast_sound ch2B_vst_chk_2165 (by omega) (by omega) else (if h : i < 220922 then checkRangeFast_sound ch2B_vst_chk_2166 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2167 (by omega) (by omega))))
                  else
                    if h : i < 221518 then
                      (if h : i < 221268 then (if h : i < 221161 then checkRangeFast_sound ch2B_vst_chk_2168 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2169 (by omega) (by omega)) else (if h : i < 221386 then checkRangeFast_sound ch2B_vst_chk_2170 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2171 (by omega) (by omega)))
                    else
                      (if h : i < 221726 then (if h : i < 221618 then checkRangeFast_sound ch2B_vst_chk_2172 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2173 (by omega) (by omega)) else (if h : i < 221828 then checkRangeFast_sound ch2B_vst_chk_2174 (by omega) (by omega) else (if h : i < 221931 then checkRangeFast_sound ch2B_vst_chk_2175 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2176 (by omega) (by omega))))
            else
              if h : i < 226082 then
                if h : i < 224004 then
                  if h : i < 222971 then
                    (if h : i < 222564 then (if h : i < 222306 then (if h : i < 222167 then checkRangeFast_sound ch2B_vst_chk_2177 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2178 (by omega) (by omega)) else (if h : i < 222443 then checkRangeFast_sound ch2B_vst_chk_2179 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2180 (by omega) (by omega))) else (if h : i < 222785 then (if h : i < 222673 then checkRangeFast_sound ch2B_vst_chk_2181 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2182 (by omega) (by omega)) else (if h : i < 222884 then checkRangeFast_sound ch2B_vst_chk_2183 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2184 (by omega) (by omega))))
                  else
                    if h : i < 223436 then
                      (if h : i < 223210 then (if h : i < 223093 then checkRangeFast_sound ch2B_vst_chk_2185 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2186 (by omega) (by omega)) else (if h : i < 223337 then checkRangeFast_sound ch2B_vst_chk_2187 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2188 (by omega) (by omega)))
                    else
                      (if h : i < 223658 then (if h : i < 223550 then checkRangeFast_sound ch2B_vst_chk_2189 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2190 (by omega) (by omega)) else (if h : i < 223782 then checkRangeFast_sound ch2B_vst_chk_2191 (by omega) (by omega) else (if h : i < 223890 then checkRangeFast_sound ch2B_vst_chk_2192 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2193 (by omega) (by omega))))
                else
                  if h : i < 225057 then
                    if h : i < 224507 then
                      (if h : i < 224260 then (if h : i < 224128 then checkRangeFast_sound ch2B_vst_chk_2194 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2195 (by omega) (by omega)) else (if h : i < 224380 then checkRangeFast_sound ch2B_vst_chk_2196 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2197 (by omega) (by omega)))
                    else
                      (if h : i < 224748 then (if h : i < 224611 then checkRangeFast_sound ch2B_vst_chk_2198 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2199 (by omega) (by omega)) else (if h : i < 224865 then checkRangeFast_sound ch2B_vst_chk_2200 (by omega) (by omega) else (if h : i < 224947 then checkRangeFast_sound ch2B_vst_chk_2201 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2202 (by omega) (by omega))))
                  else
                    if h : i < 225516 then
                      (if h : i < 225276 then (if h : i < 225162 then checkRangeFast_sound ch2B_vst_chk_2203 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2204 (by omega) (by omega)) else (if h : i < 225399 then checkRangeFast_sound ch2B_vst_chk_2205 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2206 (by omega) (by omega)))
                    else
                      (if h : i < 225755 then (if h : i < 225626 then checkRangeFast_sound ch2B_vst_chk_2207 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2208 (by omega) (by omega)) else (if h : i < 225861 then checkRangeFast_sound ch2B_vst_chk_2209 (by omega) (by omega) else (if h : i < 225953 then checkRangeFast_sound ch2B_vst_chk_2210 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2211 (by omega) (by omega))))
              else
                if h : i < 228204 then
                  if h : i < 227172 then
                    if h : i < 226595 then
                      (if h : i < 226321 then (if h : i < 226192 then checkRangeFast_sound ch2B_vst_chk_2212 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2213 (by omega) (by omega)) else (if h : i < 226433 then checkRangeFast_sound ch2B_vst_chk_2214 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2215 (by omega) (by omega)))
                    else
                      (if h : i < 226836 then (if h : i < 226703 then checkRangeFast_sound ch2B_vst_chk_2216 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2217 (by omega) (by omega)) else (if h : i < 226933 then checkRangeFast_sound ch2B_vst_chk_2218 (by omega) (by omega) else (if h : i < 227051 then checkRangeFast_sound ch2B_vst_chk_2219 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2220 (by omega) (by omega))))
                  else
                    if h : i < 227623 then
                      (if h : i < 227400 then (if h : i < 227258 then checkRangeFast_sound ch2B_vst_chk_2221 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2222 (by omega) (by omega)) else (if h : i < 227510 then checkRangeFast_sound ch2B_vst_chk_2223 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2224 (by omega) (by omega)))
                    else
                      (if h : i < 227845 then (if h : i < 227742 then checkRangeFast_sound ch2B_vst_chk_2225 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2226 (by omega) (by omega)) else (if h : i < 227970 then checkRangeFast_sound ch2B_vst_chk_2227 (by omega) (by omega) else (if h : i < 228080 then checkRangeFast_sound ch2B_vst_chk_2228 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2229 (by omega) (by omega))))
                else
                  if h : i < 229227 then
                    if h : i < 228687 then
                      (if h : i < 228463 then (if h : i < 228314 then checkRangeFast_sound ch2B_vst_chk_2230 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2231 (by omega) (by omega)) else (if h : i < 228567 then checkRangeFast_sound ch2B_vst_chk_2232 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2233 (by omega) (by omega)))
                    else
                      (if h : i < 228900 then (if h : i < 228805 then checkRangeFast_sound ch2B_vst_chk_2234 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2235 (by omega) (by omega)) else (if h : i < 229028 then checkRangeFast_sound ch2B_vst_chk_2236 (by omega) (by omega) else (if h : i < 229118 then checkRangeFast_sound ch2B_vst_chk_2237 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2238 (by omega) (by omega))))
                  else
                    if h : i < 229683 then
                      (if h : i < 229454 then (if h : i < 229334 then checkRangeFast_sound ch2B_vst_chk_2239 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2240 (by omega) (by omega)) else (if h : i < 229575 then checkRangeFast_sound ch2B_vst_chk_2241 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2242 (by omega) (by omega)))
                    else
                      (if h : i < 229918 then (if h : i < 229784 then checkRangeFast_sound ch2B_vst_chk_2243 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2244 (by omega) (by omega)) else (if h : i < 230042 then checkRangeFast_sound ch2B_vst_chk_2245 (by omega) (by omega) else (if h : i < 230145 then checkRangeFast_sound ch2B_vst_chk_2246 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2247 (by omega) (by omega))))

private theorem ch2B_vst_all_4 : ∀ i, 230283 ≤ i → i < 296365 → (checkVStepAt ch2B_Ns ch2B_Nrcp ch2B_vecs ch2B_stepTbl ch2B_vStep) i = true := fun i hlo hi =>
        if h : i < 262562 then
          if h : i < 245847 then
            if h : i < 238628 then
              if h : i < 234317 then
                if h : i < 232220 then
                  if h : i < 231149 then
                    (if h : i < 230732 then (if h : i < 230489 then (if h : i < 230379 then checkRangeFast_sound ch2B_vst_chk_2248 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2249 (by omega) (by omega)) else (if h : i < 230621 then checkRangeFast_sound ch2B_vst_chk_2250 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2251 (by omega) (by omega))) else (if h : i < 230912 then (if h : i < 230822 then checkRangeFast_sound ch2B_vst_chk_2252 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2253 (by omega) (by omega)) else (if h : i < 231032 then checkRangeFast_sound ch2B_vst_chk_2254 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2255 (by omega) (by omega))))
                  else
                    if h : i < 231587 then
                      (if h : i < 231355 then (if h : i < 231253 then checkRangeFast_sound ch2B_vst_chk_2256 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2257 (by omega) (by omega)) else (if h : i < 231482 then checkRangeFast_sound ch2B_vst_chk_2258 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2259 (by omega) (by omega)))
                    else
                      (if h : i < 231834 then (if h : i < 231707 then checkRangeFast_sound ch2B_vst_chk_2260 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2261 (by omega) (by omega)) else (if h : i < 231964 then checkRangeFast_sound ch2B_vst_chk_2262 (by omega) (by omega) else (if h : i < 232111 then checkRangeFast_sound ch2B_vst_chk_2263 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2264 (by omega) (by omega))))
                else
                  if h : i < 233260 then
                    if h : i < 232688 then
                      (if h : i < 232470 then (if h : i < 232330 then checkRangeFast_sound ch2B_vst_chk_2265 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2266 (by omega) (by omega)) else (if h : i < 232558 then checkRangeFast_sound ch2B_vst_chk_2267 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2268 (by omega) (by omega)))
                    else
                      (if h : i < 232928 then (if h : i < 232806 then checkRangeFast_sound ch2B_vst_chk_2269 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2270 (by omega) (by omega)) else (if h : i < 233042 then checkRangeFast_sound ch2B_vst_chk_2271 (by omega) (by omega) else (if h : i < 233148 then checkRangeFast_sound ch2B_vst_chk_2272 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2273 (by omega) (by omega))))
                  else
                    if h : i < 233715 then
                      (if h : i < 233479 then (if h : i < 233371 then checkRangeFast_sound ch2B_vst_chk_2274 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2275 (by omega) (by omega)) else (if h : i < 233584 then checkRangeFast_sound ch2B_vst_chk_2276 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2277 (by omega) (by omega)))
                    else
                      (if h : i < 233962 then (if h : i < 233824 then checkRangeFast_sound ch2B_vst_chk_2278 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2279 (by omega) (by omega)) else (if h : i < 234070 then checkRangeFast_sound ch2B_vst_chk_2280 (by omega) (by omega) else (if h : i < 234200 then checkRangeFast_sound ch2B_vst_chk_2281 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2282 (by omega) (by omega))))
              else
                if h : i < 236412 then
                  if h : i < 235275 then
                    (if h : i < 234813 then (if h : i < 234590 then (if h : i < 234458 then checkRangeFast_sound ch2B_vst_chk_2283 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2284 (by omega) (by omega)) else (if h : i < 234712 then checkRangeFast_sound ch2B_vst_chk_2285 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2286 (by omega) (by omega))) else (if h : i < 235063 then (if h : i < 234939 then checkRangeFast_sound ch2B_vst_chk_2287 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2288 (by omega) (by omega)) else (if h : i < 235166 then checkRangeFast_sound ch2B_vst_chk_2289 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2290 (by omega) (by omega))))
                  else
                    if h : i < 235798 then
                      (if h : i < 235553 then (if h : i < 235425 then checkRangeFast_sound ch2B_vst_chk_2291 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2292 (by omega) (by omega)) else (if h : i < 235686 then checkRangeFast_sound ch2B_vst_chk_2293 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2294 (by omega) (by omega)))
                    else
                      (if h : i < 236045 then (if h : i < 235922 then checkRangeFast_sound ch2B_vst_chk_2295 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2296 (by omega) (by omega)) else (if h : i < 236164 then checkRangeFast_sound ch2B_vst_chk_2297 (by omega) (by omega) else (if h : i < 236290 then checkRangeFast_sound ch2B_vst_chk_2298 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2299 (by omega) (by omega))))
                else
                  if h : i < 237516 then
                    if h : i < 236881 then
                      (if h : i < 236654 then (if h : i < 236542 then checkRangeFast_sound ch2B_vst_chk_2300 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2301 (by omega) (by omega)) else (if h : i < 236777 then checkRangeFast_sound ch2B_vst_chk_2302 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2303 (by omega) (by omega)))
                    else
                      (if h : i < 237136 then (if h : i < 237002 then checkRangeFast_sound ch2B_vst_chk_2304 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2305 (by omega) (by omega)) else (if h : i < 237267 then checkRangeFast_sound ch2B_vst_chk_2306 (by omega) (by omega) else (if h : i < 237385 then checkRangeFast_sound ch2B_vst_chk_2307 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2308 (by omega) (by omega))))
                  else
                    if h : i < 238033 then
                      (if h : i < 237760 then (if h : i < 237641 then checkRangeFast_sound ch2B_vst_chk_2309 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2310 (by omega) (by omega)) else (if h : i < 237891 then checkRangeFast_sound ch2B_vst_chk_2311 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2312 (by omega) (by omega)))
                    else
                      (if h : i < 238251 then (if h : i < 238159 then checkRangeFast_sound ch2B_vst_chk_2313 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2314 (by omega) (by omega)) else (if h : i < 238364 then checkRangeFast_sound ch2B_vst_chk_2315 (by omega) (by omega) else (if h : i < 238491 then checkRangeFast_sound ch2B_vst_chk_2316 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2317 (by omega) (by omega))))
            else
              if h : i < 242608 then
                if h : i < 240741 then
                  if h : i < 239653 then
                    (if h : i < 239163 then (if h : i < 238862 then (if h : i < 238737 then checkRangeFast_sound ch2B_vst_chk_2318 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2319 (by omega) (by omega)) else (if h : i < 239013 then checkRangeFast_sound ch2B_vst_chk_2320 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2321 (by omega) (by omega))) else (if h : i < 239388 then (if h : i < 239273 then checkRangeFast_sound ch2B_vst_chk_2322 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2323 (by omega) (by omega)) else (if h : i < 239518 then checkRangeFast_sound ch2B_vst_chk_2324 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2325 (by omega) (by omega))))
                  else
                    if h : i < 240107 then
                      (if h : i < 239902 then (if h : i < 239780 then checkRangeFast_sound ch2B_vst_chk_2326 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2327 (by omega) (by omega)) else (if h : i < 239995 then checkRangeFast_sound ch2B_vst_chk_2328 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2329 (by omega) (by omega)))
                    else
                      (if h : i < 240360 then (if h : i < 240223 then checkRangeFast_sound ch2B_vst_chk_2330 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2331 (by omega) (by omega)) else (if h : i < 240488 then checkRangeFast_sound ch2B_vst_chk_2332 (by omega) (by omega) else (if h : i < 240606 then checkRangeFast_sound ch2B_vst_chk_2333 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2334 (by omega) (by omega))))
                else
                  if h : i < 241866 then
                    if h : i < 241239 then
                      (if h : i < 240982 then (if h : i < 240870 then checkRangeFast_sound ch2B_vst_chk_2335 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2336 (by omega) (by omega)) else (if h : i < 241106 then checkRangeFast_sound ch2B_vst_chk_2337 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2338 (by omega) (by omega)))
                    else
                      (if h : i < 241507 then (if h : i < 241369 then checkRangeFast_sound ch2B_vst_chk_2339 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2340 (by omega) (by omega)) else (if h : i < 241626 then checkRangeFast_sound ch2B_vst_chk_2341 (by omega) (by omega) else (if h : i < 241786 then checkRangeFast_sound ch2B_vst_chk_2342 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2343 (by omega) (by omega))))
                  else
                    if h : i < 242157 then
                      (if h : i < 242002 then (if h : i < 241928 then checkRangeFast_sound ch2B_vst_chk_2344 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2345 (by omega) (by omega)) else (if h : i < 242079 then checkRangeFast_sound ch2B_vst_chk_2346 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2347 (by omega) (by omega)))
                    else
                      (if h : i < 242345 then (if h : i < 242248 then checkRangeFast_sound ch2B_vst_chk_2348 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2349 (by omega) (by omega)) else (if h : i < 242420 then checkRangeFast_sound ch2B_vst_chk_2350 (by omega) (by omega) else (if h : i < 242492 then checkRangeFast_sound ch2B_vst_chk_2351 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2352 (by omega) (by omega))))
              else
                if h : i < 244087 then
                  if h : i < 243282 then
                    (if h : i < 242928 then (if h : i < 242762 then (if h : i < 242687 then checkRangeFast_sound ch2B_vst_chk_2353 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2354 (by omega) (by omega)) else (if h : i < 242845 then checkRangeFast_sound ch2B_vst_chk_2355 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2356 (by omega) (by omega))) else (if h : i < 243137 then (if h : i < 243050 then checkRangeFast_sound ch2B_vst_chk_2357 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2358 (by omega) (by omega)) else (if h : i < 243212 then checkRangeFast_sound ch2B_vst_chk_2359 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2360 (by omega) (by omega))))
                  else
                    if h : i < 243627 then
                      (if h : i < 243435 then (if h : i < 243351 then checkRangeFast_sound ch2B_vst_chk_2361 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2362 (by omega) (by omega)) else (if h : i < 243545 then checkRangeFast_sound ch2B_vst_chk_2363 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2364 (by omega) (by omega)))
                    else
                      (if h : i < 243774 then (if h : i < 243704 then checkRangeFast_sound ch2B_vst_chk_2365 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2366 (by omega) (by omega)) else (if h : i < 243871 then checkRangeFast_sound ch2B_vst_chk_2367 (by omega) (by omega) else (if h : i < 243981 then checkRangeFast_sound ch2B_vst_chk_2368 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2369 (by omega) (by omega))))
                else
                  if h : i < 244944 then
                    if h : i < 244432 then
                      (if h : i < 244277 then (if h : i < 244182 then checkRangeFast_sound ch2B_vst_chk_2370 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2371 (by omega) (by omega)) else (if h : i < 244344 then checkRangeFast_sound ch2B_vst_chk_2372 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2373 (by omega) (by omega)))
                    else
                      (if h : i < 244638 then (if h : i < 244510 then checkRangeFast_sound ch2B_vst_chk_2374 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2375 (by omega) (by omega)) else (if h : i < 244760 then checkRangeFast_sound ch2B_vst_chk_2376 (by omega) (by omega) else (if h : i < 244844 then checkRangeFast_sound ch2B_vst_chk_2377 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2378 (by omega) (by omega))))
                  else
                    if h : i < 245331 then
                      (if h : i < 245154 then (if h : i < 245046 then checkRangeFast_sound ch2B_vst_chk_2379 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2380 (by omega) (by omega)) else (if h : i < 245246 then checkRangeFast_sound ch2B_vst_chk_2381 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2382 (by omega) (by omega)))
                    else
                      (if h : i < 245527 then (if h : i < 245425 then checkRangeFast_sound ch2B_vst_chk_2383 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2384 (by omega) (by omega)) else (if h : i < 245640 then checkRangeFast_sound ch2B_vst_chk_2385 (by omega) (by omega) else (if h : i < 245727 then checkRangeFast_sound ch2B_vst_chk_2386 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2387 (by omega) (by omega))))
          else
            if h : i < 253904 then
              if h : i < 249769 then
                if h : i < 247654 then
                  if h : i < 246654 then
                    (if h : i < 246256 then (if h : i < 246078 then (if h : i < 245955 then checkRangeFast_sound ch2B_vst_chk_2388 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2389 (by omega) (by omega)) else (if h : i < 246176 then checkRangeFast_sound ch2B_vst_chk_2390 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2391 (by omega) (by omega))) else (if h : i < 246428 then (if h : i < 246333 then checkRangeFast_sound ch2B_vst_chk_2392 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2393 (by omega) (by omega)) else (if h : i < 246518 then checkRangeFast_sound ch2B_vst_chk_2394 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2395 (by omega) (by omega))))
                  else
                    if h : i < 247102 then
                      (if h : i < 246875 then (if h : i < 246757 then checkRangeFast_sound ch2B_vst_chk_2396 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2397 (by omega) (by omega)) else (if h : i < 246992 then checkRangeFast_sound ch2B_vst_chk_2398 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2399 (by omega) (by omega)))
                    else
                      (if h : i < 247329 then (if h : i < 247215 then checkRangeFast_sound ch2B_vst_chk_2400 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2401 (by omega) (by omega)) else (if h : i < 247444 then checkRangeFast_sound ch2B_vst_chk_2402 (by omega) (by omega) else (if h : i < 247546 then checkRangeFast_sound ch2B_vst_chk_2403 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2404 (by omega) (by omega))))
                else
                  if h : i < 248687 then
                    if h : i < 248068 then
                      (if h : i < 247848 then (if h : i < 247751 then checkRangeFast_sound ch2B_vst_chk_2405 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2406 (by omega) (by omega)) else (if h : i < 247941 then checkRangeFast_sound ch2B_vst_chk_2407 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2408 (by omega) (by omega)))
                    else
                      (if h : i < 248325 then (if h : i < 248196 then checkRangeFast_sound ch2B_vst_chk_2409 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2410 (by omega) (by omega)) else (if h : i < 248432 then checkRangeFast_sound ch2B_vst_chk_2411 (by omega) (by omega) else (if h : i < 248547 then checkRangeFast_sound ch2B_vst_chk_2412 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2413 (by omega) (by omega))))
                  else
                    if h : i < 249226 then
                      (if h : i < 248965 then (if h : i < 248829 then checkRangeFast_sound ch2B_vst_chk_2414 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2415 (by omega) (by omega)) else (if h : i < 249094 then checkRangeFast_sound ch2B_vst_chk_2416 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2417 (by omega) (by omega)))
                    else
                      (if h : i < 249413 then (if h : i < 249315 then checkRangeFast_sound ch2B_vst_chk_2418 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2419 (by omega) (by omega)) else (if h : i < 249527 then checkRangeFast_sound ch2B_vst_chk_2420 (by omega) (by omega) else (if h : i < 249654 then checkRangeFast_sound ch2B_vst_chk_2421 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2422 (by omega) (by omega))))
              else
                if h : i < 251790 then
                  if h : i < 250780 then
                    (if h : i < 250249 then (if h : i < 250001 then (if h : i < 249900 then checkRangeFast_sound ch2B_vst_chk_2423 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2424 (by omega) (by omega)) else (if h : i < 250126 then checkRangeFast_sound ch2B_vst_chk_2425 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2426 (by omega) (by omega))) else (if h : i < 250518 then (if h : i < 250369 then checkRangeFast_sound ch2B_vst_chk_2427 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2428 (by omega) (by omega)) else (if h : i < 250647 then checkRangeFast_sound ch2B_vst_chk_2429 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2430 (by omega) (by omega))))
                  else
                    if h : i < 251216 then
                      (if h : i < 250988 then (if h : i < 250872 then checkRangeFast_sound ch2B_vst_chk_2431 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2432 (by omega) (by omega)) else (if h : i < 251115 then checkRangeFast_sound ch2B_vst_chk_2433 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2434 (by omega) (by omega)))
                    else
                      (if h : i < 251417 then (if h : i < 251316 then checkRangeFast_sound ch2B_vst_chk_2435 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2436 (by omega) (by omega)) else (if h : i < 251540 then checkRangeFast_sound ch2B_vst_chk_2437 (by omega) (by omega) else (if h : i < 251673 then checkRangeFast_sound ch2B_vst_chk_2438 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2439 (by omega) (by omega))))
                else
                  if h : i < 252905 then
                    if h : i < 252271 then
                      (if h : i < 252032 then (if h : i < 251924 then checkRangeFast_sound ch2B_vst_chk_2440 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2441 (by omega) (by omega)) else (if h : i < 252159 then checkRangeFast_sound ch2B_vst_chk_2442 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2443 (by omega) (by omega)))
                    else
                      (if h : i < 252533 then (if h : i < 252421 then checkRangeFast_sound ch2B_vst_chk_2444 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2445 (by omega) (by omega)) else (if h : i < 252674 then checkRangeFast_sound ch2B_vst_chk_2446 (by omega) (by omega) else (if h : i < 252784 then checkRangeFast_sound ch2B_vst_chk_2447 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2448 (by omega) (by omega))))
                  else
                    if h : i < 253342 then
                      (if h : i < 253152 then (if h : i < 253015 then checkRangeFast_sound ch2B_vst_chk_2449 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2450 (by omega) (by omega)) else (if h : i < 253257 then checkRangeFast_sound ch2B_vst_chk_2451 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2452 (by omega) (by omega)))
                    else
                      (if h : i < 253541 then (if h : i < 253439 then checkRangeFast_sound ch2B_vst_chk_2453 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2454 (by omega) (by omega)) else (if h : i < 253661 then checkRangeFast_sound ch2B_vst_chk_2455 (by omega) (by omega) else (if h : i < 253774 then checkRangeFast_sound ch2B_vst_chk_2456 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2457 (by omega) (by omega))))
            else
              if h : i < 257995 then
                if h : i < 255876 then
                  if h : i < 254902 then
                    (if h : i < 254373 then (if h : i < 254147 then (if h : i < 254018 then checkRangeFast_sound ch2B_vst_chk_2458 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2459 (by omega) (by omega)) else (if h : i < 254268 then checkRangeFast_sound ch2B_vst_chk_2460 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2461 (by omega) (by omega))) else (if h : i < 254654 then (if h : i < 254525 then checkRangeFast_sound ch2B_vst_chk_2462 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2463 (by omega) (by omega)) else (if h : i < 254796 then checkRangeFast_sound ch2B_vst_chk_2464 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2465 (by omega) (by omega))))
                  else
                    if h : i < 255319 then
                      (if h : i < 255097 then (if h : i < 254993 then checkRangeFast_sound ch2B_vst_chk_2466 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2467 (by omega) (by omega)) else (if h : i < 255199 then checkRangeFast_sound ch2B_vst_chk_2468 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2469 (by omega) (by omega)))
                    else
                      (if h : i < 255556 then (if h : i < 255449 then checkRangeFast_sound ch2B_vst_chk_2470 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2471 (by omega) (by omega)) else (if h : i < 255670 then checkRangeFast_sound ch2B_vst_chk_2472 (by omega) (by omega) else (if h : i < 255782 then checkRangeFast_sound ch2B_vst_chk_2473 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2474 (by omega) (by omega))))
                else
                  if h : i < 256873 then
                    if h : i < 256284 then
                      (if h : i < 256086 then (if h : i < 255970 then checkRangeFast_sound ch2B_vst_chk_2475 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2476 (by omega) (by omega)) else (if h : i < 256191 then checkRangeFast_sound ch2B_vst_chk_2477 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2478 (by omega) (by omega)))
                    else
                      (if h : i < 256489 then (if h : i < 256379 then checkRangeFast_sound ch2B_vst_chk_2479 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2480 (by omega) (by omega)) else (if h : i < 256616 then checkRangeFast_sound ch2B_vst_chk_2481 (by omega) (by omega) else (if h : i < 256758 then checkRangeFast_sound ch2B_vst_chk_2482 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2483 (by omega) (by omega))))
                  else
                    if h : i < 257355 then
                      (if h : i < 257134 then (if h : i < 257009 then checkRangeFast_sound ch2B_vst_chk_2484 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2485 (by omega) (by omega)) else (if h : i < 257249 then checkRangeFast_sound ch2B_vst_chk_2486 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2487 (by omega) (by omega)))
                    else
                      (if h : i < 257599 then (if h : i < 257486 then checkRangeFast_sound ch2B_vst_chk_2488 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2489 (by omega) (by omega)) else (if h : i < 257756 then checkRangeFast_sound ch2B_vst_chk_2490 (by omega) (by omega) else (if h : i < 257894 then checkRangeFast_sound ch2B_vst_chk_2491 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2492 (by omega) (by omega))))
              else
                if h : i < 260322 then
                  if h : i < 259138 then
                    if h : i < 258484 then
                      (if h : i < 258273 then (if h : i < 258146 then checkRangeFast_sound ch2B_vst_chk_2493 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2494 (by omega) (by omega)) else (if h : i < 258368 then checkRangeFast_sound ch2B_vst_chk_2495 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2496 (by omega) (by omega)))
                    else
                      (if h : i < 258721 then (if h : i < 258609 then checkRangeFast_sound ch2B_vst_chk_2497 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2498 (by omega) (by omega)) else (if h : i < 258856 then checkRangeFast_sound ch2B_vst_chk_2499 (by omega) (by omega) else (if h : i < 259016 then checkRangeFast_sound ch2B_vst_chk_2500 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2501 (by omega) (by omega))))
                  else
                    if h : i < 259663 then
                      (if h : i < 259416 then (if h : i < 259296 then checkRangeFast_sound ch2B_vst_chk_2502 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2503 (by omega) (by omega)) else (if h : i < 259559 then checkRangeFast_sound ch2B_vst_chk_2504 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2505 (by omega) (by omega)))
                    else
                      (if h : i < 259924 then (if h : i < 259797 then checkRangeFast_sound ch2B_vst_chk_2506 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2507 (by omega) (by omega)) else (if h : i < 260042 then checkRangeFast_sound ch2B_vst_chk_2508 (by omega) (by omega) else (if h : i < 260183 then checkRangeFast_sound ch2B_vst_chk_2509 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2510 (by omega) (by omega))))
                else
                  if h : i < 261401 then
                    if h : i < 260808 then
                      (if h : i < 260579 then (if h : i < 260456 then checkRangeFast_sound ch2B_vst_chk_2511 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2512 (by omega) (by omega)) else (if h : i < 260699 then checkRangeFast_sound ch2B_vst_chk_2513 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2514 (by omega) (by omega)))
                    else
                      (if h : i < 260998 then (if h : i < 260896 then checkRangeFast_sound ch2B_vst_chk_2515 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2516 (by omega) (by omega)) else (if h : i < 261126 then checkRangeFast_sound ch2B_vst_chk_2517 (by omega) (by omega) else (if h : i < 261271 then checkRangeFast_sound ch2B_vst_chk_2518 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2519 (by omega) (by omega))))
                  else
                    if h : i < 261936 then
                      (if h : i < 261673 then (if h : i < 261521 then checkRangeFast_sound ch2B_vst_chk_2520 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2521 (by omega) (by omega)) else (if h : i < 261813 then checkRangeFast_sound ch2B_vst_chk_2522 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2523 (by omega) (by omega)))
                    else
                      (if h : i < 262146 then (if h : i < 262036 then checkRangeFast_sound ch2B_vst_chk_2524 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2525 (by omega) (by omega)) else (if h : i < 262276 then checkRangeFast_sound ch2B_vst_chk_2526 (by omega) (by omega) else (if h : i < 262419 then checkRangeFast_sound ch2B_vst_chk_2527 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2528 (by omega) (by omega))))
        else
          if h : i < 280984 then
            if h : i < 271604 then
              if h : i < 267092 then
                if h : i < 264740 then
                  if h : i < 263580 then
                    (if h : i < 263111 then (if h : i < 262831 then (if h : i < 262688 then checkRangeFast_sound ch2B_vst_chk_2529 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2530 (by omega) (by omega)) else (if h : i < 262954 then checkRangeFast_sound ch2B_vst_chk_2531 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2532 (by omega) (by omega))) else (if h : i < 263375 then (if h : i < 263251 then checkRangeFast_sound ch2B_vst_chk_2533 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2534 (by omega) (by omega)) else (if h : i < 263493 then checkRangeFast_sound ch2B_vst_chk_2535 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2536 (by omega) (by omega))))
                  else
                    if h : i < 264097 then
                      (if h : i < 263819 then (if h : i < 263698 then checkRangeFast_sound ch2B_vst_chk_2537 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2538 (by omega) (by omega)) else (if h : i < 263947 then checkRangeFast_sound ch2B_vst_chk_2539 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2540 (by omega) (by omega)))
                    else
                      (if h : i < 264363 then (if h : i < 264237 then checkRangeFast_sound ch2B_vst_chk_2541 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2542 (by omega) (by omega)) else (if h : i < 264496 then checkRangeFast_sound ch2B_vst_chk_2543 (by omega) (by omega) else (if h : i < 264612 then checkRangeFast_sound ch2B_vst_chk_2544 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2545 (by omega) (by omega))))
                else
                  if h : i < 265950 then
                    if h : i < 265243 then
                      (if h : i < 264985 then (if h : i < 264857 then checkRangeFast_sound ch2B_vst_chk_2546 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2547 (by omega) (by omega)) else (if h : i < 265131 then checkRangeFast_sound ch2B_vst_chk_2548 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2549 (by omega) (by omega)))
                    else
                      (if h : i < 265538 then (if h : i < 265412 then checkRangeFast_sound ch2B_vst_chk_2550 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2551 (by omega) (by omega)) else (if h : i < 265683 then checkRangeFast_sound ch2B_vst_chk_2552 (by omega) (by omega) else (if h : i < 265798 then checkRangeFast_sound ch2B_vst_chk_2553 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2554 (by omega) (by omega))))
                  else
                    if h : i < 266439 then
                      (if h : i < 266203 then (if h : i < 266085 then checkRangeFast_sound ch2B_vst_chk_2555 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2556 (by omega) (by omega)) else (if h : i < 266319 then checkRangeFast_sound ch2B_vst_chk_2557 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2558 (by omega) (by omega)))
                    else
                      (if h : i < 266720 then (if h : i < 266577 then checkRangeFast_sound ch2B_vst_chk_2559 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2560 (by omega) (by omega)) else (if h : i < 266853 then checkRangeFast_sound ch2B_vst_chk_2561 (by omega) (by omega) else (if h : i < 266971 then checkRangeFast_sound ch2B_vst_chk_2562 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2563 (by omega) (by omega))))
              else
                if h : i < 269325 then
                  if h : i < 268137 then
                    (if h : i < 267593 then (if h : i < 267326 then (if h : i < 267199 then checkRangeFast_sound ch2B_vst_chk_2564 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2565 (by omega) (by omega)) else (if h : i < 267472 then checkRangeFast_sound ch2B_vst_chk_2566 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2567 (by omega) (by omega))) else (if h : i < 267851 then (if h : i < 267733 then checkRangeFast_sound ch2B_vst_chk_2568 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2569 (by omega) (by omega)) else (if h : i < 268006 then checkRangeFast_sound ch2B_vst_chk_2570 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2571 (by omega) (by omega))))
                  else
                    if h : i < 268689 then
                      (if h : i < 268403 then (if h : i < 268275 then checkRangeFast_sound ch2B_vst_chk_2572 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2573 (by omega) (by omega)) else (if h : i < 268557 then checkRangeFast_sound ch2B_vst_chk_2574 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2575 (by omega) (by omega)))
                    else
                      (if h : i < 268971 then (if h : i < 268863 then checkRangeFast_sound ch2B_vst_chk_2576 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2577 (by omega) (by omega)) else (if h : i < 269093 then checkRangeFast_sound ch2B_vst_chk_2578 (by omega) (by omega) else (if h : i < 269208 then checkRangeFast_sound ch2B_vst_chk_2579 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2580 (by omega) (by omega))))
                else
                  if h : i < 270470 then
                    if h : i < 269798 then
                      (if h : i < 269564 then (if h : i < 269447 then checkRangeFast_sound ch2B_vst_chk_2581 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2582 (by omega) (by omega)) else (if h : i < 269667 then checkRangeFast_sound ch2B_vst_chk_2583 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2584 (by omega) (by omega)))
                    else
                      (if h : i < 270069 then (if h : i < 269950 then checkRangeFast_sound ch2B_vst_chk_2585 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2586 (by omega) (by omega)) else (if h : i < 270188 then checkRangeFast_sound ch2B_vst_chk_2587 (by omega) (by omega) else (if h : i < 270336 then checkRangeFast_sound ch2B_vst_chk_2588 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2589 (by omega) (by omega))))
                  else
                    if h : i < 270988 then
                      (if h : i < 270748 then (if h : i < 270601 then checkRangeFast_sound ch2B_vst_chk_2590 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2591 (by omega) (by omega)) else (if h : i < 270871 then checkRangeFast_sound ch2B_vst_chk_2592 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2593 (by omega) (by omega)))
                    else
                      (if h : i < 271245 then (if h : i < 271133 then checkRangeFast_sound ch2B_vst_chk_2594 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2595 (by omega) (by omega)) else (if h : i < 271368 then checkRangeFast_sound ch2B_vst_chk_2596 (by omega) (by omega) else (if h : i < 271479 then checkRangeFast_sound ch2B_vst_chk_2597 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2598 (by omega) (by omega))))
            else
              if h : i < 276212 then
                if h : i < 273791 then
                  if h : i < 272645 then
                    (if h : i < 272117 then (if h : i < 271862 then (if h : i < 271745 then checkRangeFast_sound ch2B_vst_chk_2599 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2600 (by omega) (by omega)) else (if h : i < 271970 then checkRangeFast_sound ch2B_vst_chk_2601 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2602 (by omega) (by omega))) else (if h : i < 272371 then (if h : i < 272249 then checkRangeFast_sound ch2B_vst_chk_2603 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2604 (by omega) (by omega)) else (if h : i < 272496 then checkRangeFast_sound ch2B_vst_chk_2605 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2606 (by omega) (by omega))))
                  else
                    if h : i < 273194 then
                      (if h : i < 272921 then (if h : i < 272772 then checkRangeFast_sound ch2B_vst_chk_2607 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2608 (by omega) (by omega)) else (if h : i < 273065 then checkRangeFast_sound ch2B_vst_chk_2609 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2610 (by omega) (by omega)))
                    else
                      (if h : i < 273427 then (if h : i < 273307 then checkRangeFast_sound ch2B_vst_chk_2611 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2612 (by omega) (by omega)) else (if h : i < 273541 then checkRangeFast_sound ch2B_vst_chk_2613 (by omega) (by omega) else (if h : i < 273677 then checkRangeFast_sound ch2B_vst_chk_2614 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2615 (by omega) (by omega))))
                else
                  if h : i < 275010 then
                    if h : i < 274333 then
                      (if h : i < 274053 then (if h : i < 273923 then checkRangeFast_sound ch2B_vst_chk_2616 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2617 (by omega) (by omega)) else (if h : i < 274182 then checkRangeFast_sound ch2B_vst_chk_2618 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2619 (by omega) (by omega)))
                    else
                      (if h : i < 274602 then (if h : i < 274464 then checkRangeFast_sound ch2B_vst_chk_2620 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2621 (by omega) (by omega)) else (if h : i < 274728 then checkRangeFast_sound ch2B_vst_chk_2622 (by omega) (by omega) else (if h : i < 274879 then checkRangeFast_sound ch2B_vst_chk_2623 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2624 (by omega) (by omega))))
                  else
                    if h : i < 275535 then
                      (if h : i < 275271 then (if h : i < 275138 then checkRangeFast_sound ch2B_vst_chk_2625 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2626 (by omega) (by omega)) else (if h : i < 275396 then checkRangeFast_sound ch2B_vst_chk_2627 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2628 (by omega) (by omega)))
                    else
                      (if h : i < 275839 then (if h : i < 275692 then checkRangeFast_sound ch2B_vst_chk_2629 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2630 (by omega) (by omega)) else (if h : i < 275965 then checkRangeFast_sound ch2B_vst_chk_2631 (by omega) (by omega) else (if h : i < 276105 then checkRangeFast_sound ch2B_vst_chk_2632 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2633 (by omega) (by omega))))
              else
                if h : i < 278538 then
                  if h : i < 277365 then
                    (if h : i < 276827 then (if h : i < 276533 then (if h : i < 276375 then checkRangeFast_sound ch2B_vst_chk_2634 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2635 (by omega) (by omega)) else (if h : i < 276658 then checkRangeFast_sound ch2B_vst_chk_2636 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2637 (by omega) (by omega))) else (if h : i < 277085 then (if h : i < 276961 then checkRangeFast_sound ch2B_vst_chk_2638 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2639 (by omega) (by omega)) else (if h : i < 277226 then checkRangeFast_sound ch2B_vst_chk_2640 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2641 (by omega) (by omega))))
                  else
                    if h : i < 277855 then
                      (if h : i < 277616 then (if h : i < 277486 then checkRangeFast_sound ch2B_vst_chk_2642 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2643 (by omega) (by omega)) else (if h : i < 277741 then checkRangeFast_sound ch2B_vst_chk_2644 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2645 (by omega) (by omega)))
                    else
                      (if h : i < 278116 then (if h : i < 277994 then checkRangeFast_sound ch2B_vst_chk_2646 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2647 (by omega) (by omega)) else (if h : i < 278265 then checkRangeFast_sound ch2B_vst_chk_2648 (by omega) (by omega) else (if h : i < 278405 then checkRangeFast_sound ch2B_vst_chk_2649 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2650 (by omega) (by omega))))
                else
                  if h : i < 279754 then
                    if h : i < 279044 then
                      (if h : i < 278781 then (if h : i < 278666 then checkRangeFast_sound ch2B_vst_chk_2651 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2652 (by omega) (by omega)) else (if h : i < 278919 then checkRangeFast_sound ch2B_vst_chk_2653 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2654 (by omega) (by omega)))
                    else
                      (if h : i < 279320 then (if h : i < 279180 then checkRangeFast_sound ch2B_vst_chk_2655 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2656 (by omega) (by omega)) else (if h : i < 279449 then checkRangeFast_sound ch2B_vst_chk_2657 (by omega) (by omega) else (if h : i < 279607 then checkRangeFast_sound ch2B_vst_chk_2658 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2659 (by omega) (by omega))))
                  else
                    if h : i < 280282 then
                      (if h : i < 280055 then (if h : i < 279925 then checkRangeFast_sound ch2B_vst_chk_2660 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2661 (by omega) (by omega)) else (if h : i < 280164 then checkRangeFast_sound ch2B_vst_chk_2662 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2663 (by omega) (by omega)))
                    else
                      (if h : i < 280556 then (if h : i < 280425 then checkRangeFast_sound ch2B_vst_chk_2664 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2665 (by omega) (by omega)) else (if h : i < 280696 then checkRangeFast_sound ch2B_vst_chk_2666 (by omega) (by omega) else (if h : i < 280830 then checkRangeFast_sound ch2B_vst_chk_2667 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2668 (by omega) (by omega))))
          else
            if h : i < 288631 then
              if h : i < 285056 then
                if h : i < 283291 then
                  if h : i < 282056 then
                    (if h : i < 281516 then (if h : i < 281233 then (if h : i < 281103 then checkRangeFast_sound ch2B_vst_chk_2669 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2670 (by omega) (by omega)) else (if h : i < 281373 then checkRangeFast_sound ch2B_vst_chk_2671 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2672 (by omega) (by omega))) else (if h : i < 281791 then (if h : i < 281663 then checkRangeFast_sound ch2B_vst_chk_2673 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2674 (by omega) (by omega)) else (if h : i < 281929 then checkRangeFast_sound ch2B_vst_chk_2675 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2676 (by omega) (by omega))))
                  else
                    if h : i < 282580 then
                      (if h : i < 282327 then (if h : i < 282199 then checkRangeFast_sound ch2B_vst_chk_2677 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2678 (by omega) (by omega)) else (if h : i < 282441 then checkRangeFast_sound ch2B_vst_chk_2679 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2680 (by omega) (by omega)))
                    else
                      (if h : i < 282872 then (if h : i < 282729 then checkRangeFast_sound ch2B_vst_chk_2681 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2682 (by omega) (by omega)) else (if h : i < 283007 then checkRangeFast_sound ch2B_vst_chk_2683 (by omega) (by omega) else (if h : i < 283152 then checkRangeFast_sound ch2B_vst_chk_2684 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2685 (by omega) (by omega))))
                else
                  if h : i < 284206 then
                    if h : i < 283715 then
                      (if h : i < 283558 then (if h : i < 283462 then checkRangeFast_sound ch2B_vst_chk_2686 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2687 (by omega) (by omega)) else (if h : i < 283641 then checkRangeFast_sound ch2B_vst_chk_2688 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2689 (by omega) (by omega)))
                    else
                      (if h : i < 283915 then (if h : i < 283820 then checkRangeFast_sound ch2B_vst_chk_2690 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2691 (by omega) (by omega)) else (if h : i < 284000 then checkRangeFast_sound ch2B_vst_chk_2692 (by omega) (by omega) else (if h : i < 284101 then checkRangeFast_sound ch2B_vst_chk_2693 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2694 (by omega) (by omega))))
                  else
                    if h : i < 284568 then
                      (if h : i < 284379 then (if h : i < 284297 then checkRangeFast_sound ch2B_vst_chk_2695 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2696 (by omega) (by omega)) else (if h : i < 284479 then checkRangeFast_sound ch2B_vst_chk_2697 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2698 (by omega) (by omega)))
                    else
                      (if h : i < 284740 then (if h : i < 284654 then checkRangeFast_sound ch2B_vst_chk_2699 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2700 (by omega) (by omega)) else (if h : i < 284852 then checkRangeFast_sound ch2B_vst_chk_2701 (by omega) (by omega) else (if h : i < 284951 then checkRangeFast_sound ch2B_vst_chk_2702 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2703 (by omega) (by omega))))
              else
                if h : i < 286676 then
                  if h : i < 285809 then
                    (if h : i < 285418 then (if h : i < 285238 then (if h : i < 285161 then checkRangeFast_sound ch2B_vst_chk_2704 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2705 (by omega) (by omega)) else (if h : i < 285324 then checkRangeFast_sound ch2B_vst_chk_2706 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2707 (by omega) (by omega))) else (if h : i < 285625 then (if h : i < 285524 then checkRangeFast_sound ch2B_vst_chk_2708 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2709 (by omega) (by omega)) else (if h : i < 285713 then checkRangeFast_sound ch2B_vst_chk_2710 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2711 (by omega) (by omega))))
                  else
                    if h : i < 286190 then
                      (if h : i < 285979 then (if h : i < 285898 then checkRangeFast_sound ch2B_vst_chk_2712 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2713 (by omega) (by omega)) else (if h : i < 286077 then checkRangeFast_sound ch2B_vst_chk_2714 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2715 (by omega) (by omega)))
                    else
                      (if h : i < 286396 then (if h : i < 286301 then checkRangeFast_sound ch2B_vst_chk_2716 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2717 (by omega) (by omega)) else (if h : i < 286498 then checkRangeFast_sound ch2B_vst_chk_2718 (by omega) (by omega) else (if h : i < 286583 then checkRangeFast_sound ch2B_vst_chk_2719 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2720 (by omega) (by omega))))
                else
                  if h : i < 287680 then
                    if h : i < 287096 then
                      (if h : i < 286876 then (if h : i < 286768 then checkRangeFast_sound ch2B_vst_chk_2721 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2722 (by omega) (by omega)) else (if h : i < 287004 then checkRangeFast_sound ch2B_vst_chk_2723 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2724 (by omega) (by omega)))
                    else
                      (if h : i < 287363 then (if h : i < 287232 then checkRangeFast_sound ch2B_vst_chk_2725 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2726 (by omega) (by omega)) else (if h : i < 287451 then checkRangeFast_sound ch2B_vst_chk_2727 (by omega) (by omega) else (if h : i < 287564 then checkRangeFast_sound ch2B_vst_chk_2728 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2729 (by omega) (by omega))))
                  else
                    if h : i < 288050 then
                      (if h : i < 287846 then (if h : i < 287785 then checkRangeFast_sound ch2B_vst_chk_2730 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2731 (by omega) (by omega)) else (if h : i < 287952 then checkRangeFast_sound ch2B_vst_chk_2732 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2733 (by omega) (by omega)))
                    else
                      (if h : i < 288276 then (if h : i < 288173 then checkRangeFast_sound ch2B_vst_chk_2734 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2735 (by omega) (by omega)) else (if h : i < 288399 then checkRangeFast_sound ch2B_vst_chk_2736 (by omega) (by omega) else (if h : i < 288509 then checkRangeFast_sound ch2B_vst_chk_2737 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2738 (by omega) (by omega))))
            else
              if h : i < 292428 then
                if h : i < 290448 then
                  if h : i < 289447 then
                    (if h : i < 289064 then (if h : i < 288852 then (if h : i < 288744 then checkRangeFast_sound ch2B_vst_chk_2739 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2740 (by omega) (by omega)) else (if h : i < 288951 then checkRangeFast_sound ch2B_vst_chk_2741 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2742 (by omega) (by omega))) else (if h : i < 289245 then (if h : i < 289172 then checkRangeFast_sound ch2B_vst_chk_2743 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2744 (by omega) (by omega)) else (if h : i < 289342 then checkRangeFast_sound ch2B_vst_chk_2745 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2746 (by omega) (by omega))))
                  else
                    if h : i < 289889 then
                      (if h : i < 289667 then (if h : i < 289569 then checkRangeFast_sound ch2B_vst_chk_2747 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2748 (by omega) (by omega)) else (if h : i < 289770 then checkRangeFast_sound ch2B_vst_chk_2749 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2750 (by omega) (by omega)))
                    else
                      (if h : i < 290133 then (if h : i < 290012 then checkRangeFast_sound ch2B_vst_chk_2751 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2752 (by omega) (by omega)) else (if h : i < 290226 then checkRangeFast_sound ch2B_vst_chk_2753 (by omega) (by omega) else (if h : i < 290340 then checkRangeFast_sound ch2B_vst_chk_2754 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2755 (by omega) (by omega))))
                else
                  if h : i < 291402 then
                    if h : i < 290873 then
                      (if h : i < 290655 then (if h : i < 290548 then checkRangeFast_sound ch2B_vst_chk_2756 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2757 (by omega) (by omega)) else (if h : i < 290767 then checkRangeFast_sound ch2B_vst_chk_2758 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2759 (by omega) (by omega)))
                    else
                      (if h : i < 291066 then (if h : i < 290986 then checkRangeFast_sound ch2B_vst_chk_2760 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2761 (by omega) (by omega)) else (if h : i < 291172 then checkRangeFast_sound ch2B_vst_chk_2762 (by omega) (by omega) else (if h : i < 291264 then checkRangeFast_sound ch2B_vst_chk_2763 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2764 (by omega) (by omega))))
                  else
                    if h : i < 291864 then
                      (if h : i < 291589 then (if h : i < 291494 then checkRangeFast_sound ch2B_vst_chk_2765 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2766 (by omega) (by omega)) else (if h : i < 291735 then checkRangeFast_sound ch2B_vst_chk_2767 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2768 (by omega) (by omega)))
                    else
                      (if h : i < 292098 then (if h : i < 292002 then checkRangeFast_sound ch2B_vst_chk_2769 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2770 (by omega) (by omega)) else (if h : i < 292198 then checkRangeFast_sound ch2B_vst_chk_2771 (by omega) (by omega) else (if h : i < 292321 then checkRangeFast_sound ch2B_vst_chk_2772 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2773 (by omega) (by omega))))
              else
                if h : i < 294431 then
                  if h : i < 293357 then
                    if h : i < 292854 then
                      (if h : i < 292635 then (if h : i < 292531 then checkRangeFast_sound ch2B_vst_chk_2774 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2775 (by omega) (by omega)) else (if h : i < 292740 then checkRangeFast_sound ch2B_vst_chk_2776 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2777 (by omega) (by omega)))
                    else
                      (if h : i < 293092 then (if h : i < 292975 then checkRangeFast_sound ch2B_vst_chk_2778 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2779 (by omega) (by omega)) else (if h : i < 293154 then checkRangeFast_sound ch2B_vst_chk_2780 (by omega) (by omega) else (if h : i < 293252 then checkRangeFast_sound ch2B_vst_chk_2781 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2782 (by omega) (by omega))))
                  else
                    if h : i < 293851 then
                      (if h : i < 293602 then (if h : i < 293485 then checkRangeFast_sound ch2B_vst_chk_2783 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2784 (by omega) (by omega)) else (if h : i < 293721 then checkRangeFast_sound ch2B_vst_chk_2785 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2786 (by omega) (by omega)))
                    else
                      (if h : i < 294100 then (if h : i < 293957 then checkRangeFast_sound ch2B_vst_chk_2787 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2788 (by omega) (by omega)) else (if h : i < 294209 then checkRangeFast_sound ch2B_vst_chk_2789 (by omega) (by omega) else (if h : i < 294318 then checkRangeFast_sound ch2B_vst_chk_2790 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2791 (by omega) (by omega))))
                else
                  if h : i < 295391 then
                    if h : i < 294853 then
                      (if h : i < 294623 then (if h : i < 294523 then checkRangeFast_sound ch2B_vst_chk_2792 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2793 (by omega) (by omega)) else (if h : i < 294724 then checkRangeFast_sound ch2B_vst_chk_2794 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2795 (by omega) (by omega)))
                    else
                      (if h : i < 295058 then (if h : i < 294954 then checkRangeFast_sound ch2B_vst_chk_2796 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2797 (by omega) (by omega)) else (if h : i < 295166 then checkRangeFast_sound ch2B_vst_chk_2798 (by omega) (by omega) else (if h : i < 295285 then checkRangeFast_sound ch2B_vst_chk_2799 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2800 (by omega) (by omega))))
                  else
                    if h : i < 295768 then
                      (if h : i < 295573 then (if h : i < 295496 then checkRangeFast_sound ch2B_vst_chk_2801 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2802 (by omega) (by omega)) else (if h : i < 295677 then checkRangeFast_sound ch2B_vst_chk_2803 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2804 (by omega) (by omega)))
                    else
                      (if h : i < 296014 then (if h : i < 295896 then checkRangeFast_sound ch2B_vst_chk_2805 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2806 (by omega) (by omega)) else (if h : i < 296134 then checkRangeFast_sound ch2B_vst_chk_2807 (by omega) (by omega) else (if h : i < 296258 then checkRangeFast_sound ch2B_vst_chk_2808 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2809 (by omega) (by omega))))

private theorem ch2B_vst_all_5 : ∀ i, 296365 ≤ i → i < 369486 → (checkVStepAt ch2B_Ns ch2B_Nrcp ch2B_vecs ch2B_stepTbl ch2B_vStep) i = true := fun i hlo hi =>
        if h : i < 330602 then
          if h : i < 312463 then
            if h : i < 304152 then
              if h : i < 300211 then
                if h : i < 298169 then
                  if h : i < 297193 then
                    (if h : i < 296819 then (if h : i < 296593 then (if h : i < 296499 then checkRangeFast_sound ch2B_vst_chk_2810 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2811 (by omega) (by omega)) else (if h : i < 296702 then checkRangeFast_sound ch2B_vst_chk_2812 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2813 (by omega) (by omega))) else (if h : i < 297004 then (if h : i < 296916 then checkRangeFast_sound ch2B_vst_chk_2814 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2815 (by omega) (by omega)) else (if h : i < 297102 then checkRangeFast_sound ch2B_vst_chk_2816 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2817 (by omega) (by omega))))
                  else
                    if h : i < 297643 then
                      (if h : i < 297413 then (if h : i < 297318 then checkRangeFast_sound ch2B_vst_chk_2818 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2819 (by omega) (by omega)) else (if h : i < 297524 then checkRangeFast_sound ch2B_vst_chk_2820 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2821 (by omega) (by omega)))
                    else
                      (if h : i < 297889 then (if h : i < 297760 then checkRangeFast_sound ch2B_vst_chk_2822 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2823 (by omega) (by omega)) else (if h : i < 297972 then checkRangeFast_sound ch2B_vst_chk_2824 (by omega) (by omega) else (if h : i < 298076 then checkRangeFast_sound ch2B_vst_chk_2825 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2826 (by omega) (by omega))))
                else
                  if h : i < 299235 then
                    if h : i < 298624 then
                      (if h : i < 298356 then (if h : i < 298262 then checkRangeFast_sound ch2B_vst_chk_2827 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2828 (by omega) (by omega)) else (if h : i < 298508 then checkRangeFast_sound ch2B_vst_chk_2829 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2830 (by omega) (by omega)))
                    else
                      (if h : i < 298886 then (if h : i < 298772 then checkRangeFast_sound ch2B_vst_chk_2831 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2832 (by omega) (by omega)) else (if h : i < 299019 then checkRangeFast_sound ch2B_vst_chk_2833 (by omega) (by omega) else (if h : i < 299133 then checkRangeFast_sound ch2B_vst_chk_2834 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2835 (by omega) (by omega))))
                  else
                    if h : i < 299657 then
                      (if h : i < 299449 then (if h : i < 299351 then checkRangeFast_sound ch2B_vst_chk_2836 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2837 (by omega) (by omega)) else (if h : i < 299555 then checkRangeFast_sound ch2B_vst_chk_2838 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2839 (by omega) (by omega)))
                    else
                      (if h : i < 299891 then (if h : i < 299779 then checkRangeFast_sound ch2B_vst_chk_2840 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2841 (by omega) (by omega)) else (if h : i < 300006 then checkRangeFast_sound ch2B_vst_chk_2842 (by omega) (by omega) else (if h : i < 300092 then checkRangeFast_sound ch2B_vst_chk_2843 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2844 (by omega) (by omega))))
              else
                if h : i < 302076 then
                  if h : i < 301048 then
                    (if h : i < 300672 then (if h : i < 300449 then (if h : i < 300316 then checkRangeFast_sound ch2B_vst_chk_2845 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2846 (by omega) (by omega)) else (if h : i < 300554 then checkRangeFast_sound ch2B_vst_chk_2847 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2848 (by omega) (by omega))) else (if h : i < 300868 then (if h : i < 300773 then checkRangeFast_sound ch2B_vst_chk_2849 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2850 (by omega) (by omega)) else (if h : i < 300959 then checkRangeFast_sound ch2B_vst_chk_2851 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2852 (by omega) (by omega))))
                  else
                    if h : i < 301515 then
                      (if h : i < 301266 then (if h : i < 301142 then checkRangeFast_sound ch2B_vst_chk_2853 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2854 (by omega) (by omega)) else (if h : i < 301376 then checkRangeFast_sound ch2B_vst_chk_2855 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2856 (by omega) (by omega)))
                    else
                      (if h : i < 301730 then (if h : i < 301623 then checkRangeFast_sound ch2B_vst_chk_2857 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2858 (by omega) (by omega)) else (if h : i < 301864 then checkRangeFast_sound ch2B_vst_chk_2859 (by omega) (by omega) else (if h : i < 301952 then checkRangeFast_sound ch2B_vst_chk_2860 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2861 (by omega) (by omega))))
                else
                  if h : i < 303135 then
                    if h : i < 302518 then
                      (if h : i < 302295 then (if h : i < 302179 then checkRangeFast_sound ch2B_vst_chk_2862 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2863 (by omega) (by omega)) else (if h : i < 302409 then checkRangeFast_sound ch2B_vst_chk_2864 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2865 (by omega) (by omega)))
                    else
                      (if h : i < 302753 then (if h : i < 302644 then checkRangeFast_sound ch2B_vst_chk_2866 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2867 (by omega) (by omega)) else (if h : i < 302892 then checkRangeFast_sound ch2B_vst_chk_2868 (by omega) (by omega) else (if h : i < 303026 then checkRangeFast_sound ch2B_vst_chk_2869 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2870 (by omega) (by omega))))
                  else
                    if h : i < 303595 then
                      (if h : i < 303365 then (if h : i < 303263 then checkRangeFast_sound ch2B_vst_chk_2871 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2872 (by omega) (by omega)) else (if h : i < 303496 then checkRangeFast_sound ch2B_vst_chk_2873 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2874 (by omega) (by omega)))
                    else
                      (if h : i < 303790 then (if h : i < 303688 then checkRangeFast_sound ch2B_vst_chk_2875 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2876 (by omega) (by omega)) else (if h : i < 303896 then checkRangeFast_sound ch2B_vst_chk_2877 (by omega) (by omega) else (if h : i < 304044 then checkRangeFast_sound ch2B_vst_chk_2878 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2879 (by omega) (by omega))))
            else
              if h : i < 308336 then
                if h : i < 306242 then
                  if h : i < 305123 then
                    (if h : i < 304645 then (if h : i < 304406 then (if h : i < 304298 then checkRangeFast_sound ch2B_vst_chk_2880 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2881 (by omega) (by omega)) else (if h : i < 304529 then checkRangeFast_sound ch2B_vst_chk_2882 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2883 (by omega) (by omega))) else (if h : i < 304890 then (if h : i < 304774 then checkRangeFast_sound ch2B_vst_chk_2884 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2885 (by omega) (by omega)) else (if h : i < 304998 then checkRangeFast_sound ch2B_vst_chk_2886 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2887 (by omega) (by omega))))
                  else
                    if h : i < 305616 then
                      (if h : i < 305376 then (if h : i < 305230 then checkRangeFast_sound ch2B_vst_chk_2888 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2889 (by omega) (by omega)) else (if h : i < 305478 then checkRangeFast_sound ch2B_vst_chk_2890 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2891 (by omega) (by omega)))
                    else
                      (if h : i < 305882 then (if h : i < 305751 then checkRangeFast_sound ch2B_vst_chk_2892 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2893 (by omega) (by omega)) else (if h : i < 305992 then checkRangeFast_sound ch2B_vst_chk_2894 (by omega) (by omega) else (if h : i < 306134 then checkRangeFast_sound ch2B_vst_chk_2895 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2896 (by omega) (by omega))))
                else
                  if h : i < 307290 then
                    if h : i < 306728 then
                      (if h : i < 306505 then (if h : i < 306387 then checkRangeFast_sound ch2B_vst_chk_2897 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2898 (by omega) (by omega)) else (if h : i < 306633 then checkRangeFast_sound ch2B_vst_chk_2899 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2900 (by omega) (by omega)))
                    else
                      (if h : i < 306938 then (if h : i < 306833 then checkRangeFast_sound ch2B_vst_chk_2901 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2902 (by omega) (by omega)) else (if h : i < 307048 then checkRangeFast_sound ch2B_vst_chk_2903 (by omega) (by omega) else (if h : i < 307175 then checkRangeFast_sound ch2B_vst_chk_2904 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2905 (by omega) (by omega))))
                  else
                    if h : i < 307744 then
                      (if h : i < 307505 then (if h : i < 307412 then checkRangeFast_sound ch2B_vst_chk_2906 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2907 (by omega) (by omega)) else (if h : i < 307634 then checkRangeFast_sound ch2B_vst_chk_2908 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2909 (by omega) (by omega)))
                    else
                      (if h : i < 307972 then (if h : i < 307851 then checkRangeFast_sound ch2B_vst_chk_2910 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2911 (by omega) (by omega)) else (if h : i < 308081 then checkRangeFast_sound ch2B_vst_chk_2912 (by omega) (by omega) else (if h : i < 308211 then checkRangeFast_sound ch2B_vst_chk_2913 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2914 (by omega) (by omega))))
              else
                if h : i < 310191 then
                  if h : i < 309231 then
                    (if h : i < 308767 then (if h : i < 308548 then (if h : i < 308459 then checkRangeFast_sound ch2B_vst_chk_2915 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2916 (by omega) (by omega)) else (if h : i < 308675 then checkRangeFast_sound ch2B_vst_chk_2917 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2918 (by omega) (by omega))) else (if h : i < 308982 then (if h : i < 308865 then checkRangeFast_sound ch2B_vst_chk_2919 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2920 (by omega) (by omega)) else (if h : i < 309081 then checkRangeFast_sound ch2B_vst_chk_2921 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2922 (by omega) (by omega))))
                  else
                    if h : i < 309663 then
                      (if h : i < 309434 then (if h : i < 309341 then checkRangeFast_sound ch2B_vst_chk_2923 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2924 (by omega) (by omega)) else (if h : i < 309561 then checkRangeFast_sound ch2B_vst_chk_2925 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2926 (by omega) (by omega)))
                    else
                      (if h : i < 309883 then (if h : i < 309768 then checkRangeFast_sound ch2B_vst_chk_2927 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2928 (by omega) (by omega)) else (if h : i < 309988 then checkRangeFast_sound ch2B_vst_chk_2929 (by omega) (by omega) else (if h : i < 310100 then checkRangeFast_sound ch2B_vst_chk_2930 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2931 (by omega) (by omega))))
                else
                  if h : i < 311315 then
                    if h : i < 310668 then
                      (if h : i < 310415 then (if h : i < 310301 then checkRangeFast_sound ch2B_vst_chk_2932 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2933 (by omega) (by omega)) else (if h : i < 310557 then checkRangeFast_sound ch2B_vst_chk_2934 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2935 (by omega) (by omega)))
                    else
                      (if h : i < 310947 then (if h : i < 310812 then checkRangeFast_sound ch2B_vst_chk_2936 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2937 (by omega) (by omega)) else (if h : i < 311068 then checkRangeFast_sound ch2B_vst_chk_2938 (by omega) (by omega) else (if h : i < 311199 then checkRangeFast_sound ch2B_vst_chk_2939 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2940 (by omega) (by omega))))
                  else
                    if h : i < 311824 then
                      (if h : i < 311551 then (if h : i < 311445 then checkRangeFast_sound ch2B_vst_chk_2941 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2942 (by omega) (by omega)) else (if h : i < 311690 then checkRangeFast_sound ch2B_vst_chk_2943 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2944 (by omega) (by omega)))
                    else
                      (if h : i < 312084 then (if h : i < 311955 then checkRangeFast_sound ch2B_vst_chk_2945 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2946 (by omega) (by omega)) else (if h : i < 312230 then checkRangeFast_sound ch2B_vst_chk_2947 (by omega) (by omega) else (if h : i < 312343 then checkRangeFast_sound ch2B_vst_chk_2948 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2949 (by omega) (by omega))))
          else
            if h : i < 321292 then
              if h : i < 316821 then
                if h : i < 314578 then
                  if h : i < 313426 then
                    (if h : i < 312956 then (if h : i < 312738 then (if h : i < 312618 then checkRangeFast_sound ch2B_vst_chk_2950 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2951 (by omega) (by omega)) else (if h : i < 312825 then checkRangeFast_sound ch2B_vst_chk_2952 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2953 (by omega) (by omega))) else (if h : i < 313192 then (if h : i < 313084 then checkRangeFast_sound ch2B_vst_chk_2954 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2955 (by omega) (by omega)) else (if h : i < 313314 then checkRangeFast_sound ch2B_vst_chk_2956 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2957 (by omega) (by omega))))
                  else
                    if h : i < 313941 then
                      (if h : i < 313684 then (if h : i < 313557 then checkRangeFast_sound ch2B_vst_chk_2958 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2959 (by omega) (by omega)) else (if h : i < 313801 then checkRangeFast_sound ch2B_vst_chk_2960 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2961 (by omega) (by omega)))
                    else
                      (if h : i < 314197 then (if h : i < 314066 then checkRangeFast_sound ch2B_vst_chk_2962 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2963 (by omega) (by omega)) else (if h : i < 314326 then checkRangeFast_sound ch2B_vst_chk_2964 (by omega) (by omega) else (if h : i < 314444 then checkRangeFast_sound ch2B_vst_chk_2965 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2966 (by omega) (by omega))))
                else
                  if h : i < 315693 then
                    if h : i < 315085 then
                      (if h : i < 314825 then (if h : i < 314684 then checkRangeFast_sound ch2B_vst_chk_2967 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2968 (by omega) (by omega)) else (if h : i < 314932 then checkRangeFast_sound ch2B_vst_chk_2969 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2970 (by omega) (by omega)))
                    else
                      (if h : i < 315321 then (if h : i < 315207 then checkRangeFast_sound ch2B_vst_chk_2971 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2972 (by omega) (by omega)) else (if h : i < 315458 then checkRangeFast_sound ch2B_vst_chk_2973 (by omega) (by omega) else (if h : i < 315562 then checkRangeFast_sound ch2B_vst_chk_2974 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2975 (by omega) (by omega))))
                  else
                    if h : i < 316191 then
                      (if h : i < 315923 then (if h : i < 315815 then checkRangeFast_sound ch2B_vst_chk_2976 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2977 (by omega) (by omega)) else (if h : i < 316064 then checkRangeFast_sound ch2B_vst_chk_2978 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2979 (by omega) (by omega)))
                    else
                      (if h : i < 316481 then (if h : i < 316326 then checkRangeFast_sound ch2B_vst_chk_2980 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2981 (by omega) (by omega)) else (if h : i < 316598 then checkRangeFast_sound ch2B_vst_chk_2982 (by omega) (by omega) else (if h : i < 316708 then checkRangeFast_sound ch2B_vst_chk_2983 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2984 (by omega) (by omega))))
              else
                if h : i < 318980 then
                  if h : i < 317797 then
                    (if h : i < 317294 then (if h : i < 317058 then (if h : i < 316922 then checkRangeFast_sound ch2B_vst_chk_2985 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2986 (by omega) (by omega)) else (if h : i < 317162 then checkRangeFast_sound ch2B_vst_chk_2987 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2988 (by omega) (by omega))) else (if h : i < 317537 then (if h : i < 317404 then checkRangeFast_sound ch2B_vst_chk_2989 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2990 (by omega) (by omega)) else (if h : i < 317664 then checkRangeFast_sound ch2B_vst_chk_2991 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2992 (by omega) (by omega))))
                  else
                    if h : i < 318308 then
                      (if h : i < 318024 then (if h : i < 317908 then checkRangeFast_sound ch2B_vst_chk_2993 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2994 (by omega) (by omega)) else (if h : i < 318164 then checkRangeFast_sound ch2B_vst_chk_2995 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2996 (by omega) (by omega)))
                    else
                      (if h : i < 318577 then (if h : i < 318426 then checkRangeFast_sound ch2B_vst_chk_2997 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_2998 (by omega) (by omega)) else (if h : i < 318717 then checkRangeFast_sound ch2B_vst_chk_2999 (by omega) (by omega) else (if h : i < 318858 then checkRangeFast_sound ch2B_vst_chk_3000 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3001 (by omega) (by omega))))
                else
                  if h : i < 320134 then
                    if h : i < 319484 then
                      (if h : i < 319240 then (if h : i < 319118 then checkRangeFast_sound ch2B_vst_chk_3002 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3003 (by omega) (by omega)) else (if h : i < 319359 then checkRangeFast_sound ch2B_vst_chk_3004 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3005 (by omega) (by omega)))
                    else
                      (if h : i < 319759 then (if h : i < 319603 then checkRangeFast_sound ch2B_vst_chk_3006 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3007 (by omega) (by omega)) else (if h : i < 319872 then checkRangeFast_sound ch2B_vst_chk_3008 (by omega) (by omega) else (if h : i < 320021 then checkRangeFast_sound ch2B_vst_chk_3009 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3010 (by omega) (by omega))))
                  else
                    if h : i < 320622 then
                      (if h : i < 320370 then (if h : i < 320252 then checkRangeFast_sound ch2B_vst_chk_3011 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3012 (by omega) (by omega)) else (if h : i < 320504 then checkRangeFast_sound ch2B_vst_chk_3013 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3014 (by omega) (by omega)))
                    else
                      (if h : i < 320903 then (if h : i < 320767 then checkRangeFast_sound ch2B_vst_chk_3015 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3016 (by omega) (by omega)) else (if h : i < 321009 then checkRangeFast_sound ch2B_vst_chk_3017 (by omega) (by omega) else (if h : i < 321164 then checkRangeFast_sound ch2B_vst_chk_3018 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3019 (by omega) (by omega))))
            else
              if h : i < 325792 then
                if h : i < 323449 then
                  if h : i < 322255 then
                    (if h : i < 321749 then (if h : i < 321534 then (if h : i < 321417 then checkRangeFast_sound ch2B_vst_chk_3020 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3021 (by omega) (by omega)) else (if h : i < 321648 then checkRangeFast_sound ch2B_vst_chk_3022 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3023 (by omega) (by omega))) else (if h : i < 322000 then (if h : i < 321893 then checkRangeFast_sound ch2B_vst_chk_3024 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3025 (by omega) (by omega)) else (if h : i < 322127 then checkRangeFast_sound ch2B_vst_chk_3026 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3027 (by omega) (by omega))))
                  else
                    if h : i < 322758 then
                      (if h : i < 322507 then (if h : i < 322394 then checkRangeFast_sound ch2B_vst_chk_3028 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3029 (by omega) (by omega)) else (if h : i < 322644 then checkRangeFast_sound ch2B_vst_chk_3030 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3031 (by omega) (by omega)))
                    else
                      (if h : i < 323070 then (if h : i < 322920 then checkRangeFast_sound ch2B_vst_chk_3032 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3033 (by omega) (by omega)) else (if h : i < 323185 then checkRangeFast_sound ch2B_vst_chk_3034 (by omega) (by omega) else (if h : i < 323327 then checkRangeFast_sound ch2B_vst_chk_3035 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3036 (by omega) (by omega))))
                else
                  if h : i < 324633 then
                    if h : i < 323964 then
                      (if h : i < 323720 then (if h : i < 323588 then checkRangeFast_sound ch2B_vst_chk_3037 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3038 (by omega) (by omega)) else (if h : i < 323857 then checkRangeFast_sound ch2B_vst_chk_3039 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3040 (by omega) (by omega)))
                    else
                      (if h : i < 324239 then (if h : i < 324117 then checkRangeFast_sound ch2B_vst_chk_3041 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3042 (by omega) (by omega)) else (if h : i < 324369 then checkRangeFast_sound ch2B_vst_chk_3043 (by omega) (by omega) else (if h : i < 324506 then checkRangeFast_sound ch2B_vst_chk_3044 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3045 (by omega) (by omega))))
                  else
                    if h : i < 325180 then
                      (if h : i < 324912 then (if h : i < 324771 then checkRangeFast_sound ch2B_vst_chk_3046 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3047 (by omega) (by omega)) else (if h : i < 325042 then checkRangeFast_sound ch2B_vst_chk_3048 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3049 (by omega) (by omega)))
                    else
                      (if h : i < 325428 then (if h : i < 325302 then checkRangeFast_sound ch2B_vst_chk_3050 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3051 (by omega) (by omega)) else (if h : i < 325554 then checkRangeFast_sound ch2B_vst_chk_3052 (by omega) (by omega) else (if h : i < 325677 then checkRangeFast_sound ch2B_vst_chk_3053 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3054 (by omega) (by omega))))
              else
                if h : i < 328196 then
                  if h : i < 326965 then
                    if h : i < 326303 then
                      (if h : i < 326047 then (if h : i < 325933 then checkRangeFast_sound ch2B_vst_chk_3055 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3056 (by omega) (by omega)) else (if h : i < 326165 then checkRangeFast_sound ch2B_vst_chk_3057 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3058 (by omega) (by omega)))
                    else
                      (if h : i < 326569 then (if h : i < 326435 then checkRangeFast_sound ch2B_vst_chk_3059 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3060 (by omega) (by omega)) else (if h : i < 326686 then checkRangeFast_sound ch2B_vst_chk_3061 (by omega) (by omega) else (if h : i < 326841 then checkRangeFast_sound ch2B_vst_chk_3062 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3063 (by omega) (by omega))))
                  else
                    if h : i < 327523 then
                      (if h : i < 327270 then (if h : i < 327122 then checkRangeFast_sound ch2B_vst_chk_3064 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3065 (by omega) (by omega)) else (if h : i < 327396 then checkRangeFast_sound ch2B_vst_chk_3066 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3067 (by omega) (by omega)))
                    else
                      (if h : i < 327776 then (if h : i < 327656 then checkRangeFast_sound ch2B_vst_chk_3068 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3069 (by omega) (by omega)) else (if h : i < 327908 then checkRangeFast_sound ch2B_vst_chk_3070 (by omega) (by omega) else (if h : i < 328056 then checkRangeFast_sound ch2B_vst_chk_3071 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3072 (by omega) (by omega))))
                else
                  if h : i < 329449 then
                    if h : i < 328791 then
                      (if h : i < 328494 then (if h : i < 328343 then checkRangeFast_sound ch2B_vst_chk_3073 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3074 (by omega) (by omega)) else (if h : i < 328633 then checkRangeFast_sound ch2B_vst_chk_3075 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3076 (by omega) (by omega)))
                    else
                      (if h : i < 329057 then (if h : i < 328924 then checkRangeFast_sound ch2B_vst_chk_3077 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3078 (by omega) (by omega)) else (if h : i < 329184 then checkRangeFast_sound ch2B_vst_chk_3079 (by omega) (by omega) else (if h : i < 329301 then checkRangeFast_sound ch2B_vst_chk_3080 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3081 (by omega) (by omega))))
                  else
                    if h : i < 329985 then
                      (if h : i < 329703 then (if h : i < 329568 then checkRangeFast_sound ch2B_vst_chk_3082 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3083 (by omega) (by omega)) else (if h : i < 329835 then checkRangeFast_sound ch2B_vst_chk_3084 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3085 (by omega) (by omega)))
                    else
                      (if h : i < 330251 then (if h : i < 330139 then checkRangeFast_sound ch2B_vst_chk_3086 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3087 (by omega) (by omega)) else (if h : i < 330365 then checkRangeFast_sound ch2B_vst_chk_3088 (by omega) (by omega) else (if h : i < 330496 then checkRangeFast_sound ch2B_vst_chk_3089 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3090 (by omega) (by omega))))
        else
          if h : i < 349310 then
            if h : i < 339777 then
              if h : i < 335123 then
                if h : i < 332975 then
                  if h : i < 331783 then
                    (if h : i < 331224 then (if h : i < 330917 then (if h : i < 330756 then checkRangeFast_sound ch2B_vst_chk_3091 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3092 (by omega) (by omega)) else (if h : i < 331063 then checkRangeFast_sound ch2B_vst_chk_3093 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3094 (by omega) (by omega))) else (if h : i < 331491 then (if h : i < 331372 then checkRangeFast_sound ch2B_vst_chk_3095 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3096 (by omega) (by omega)) else (if h : i < 331647 then checkRangeFast_sound ch2B_vst_chk_3097 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3098 (by omega) (by omega))))
                  else
                    if h : i < 332309 then
                      (if h : i < 332043 then (if h : i < 331909 then checkRangeFast_sound ch2B_vst_chk_3099 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3100 (by omega) (by omega)) else (if h : i < 332150 then checkRangeFast_sound ch2B_vst_chk_3101 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3102 (by omega) (by omega)))
                    else
                      (if h : i < 332578 then (if h : i < 332441 then checkRangeFast_sound ch2B_vst_chk_3103 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3104 (by omega) (by omega)) else (if h : i < 332695 then checkRangeFast_sound ch2B_vst_chk_3105 (by omega) (by omega) else (if h : i < 332846 then checkRangeFast_sound ch2B_vst_chk_3106 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3107 (by omega) (by omega))))
                else
                  if h : i < 334063 then
                    if h : i < 333520 then
                      (if h : i < 333245 then (if h : i < 333098 then checkRangeFast_sound ch2B_vst_chk_3108 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3109 (by omega) (by omega)) else (if h : i < 333405 then checkRangeFast_sound ch2B_vst_chk_3110 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3111 (by omega) (by omega)))
                    else
                      (if h : i < 333719 then (if h : i < 333615 then checkRangeFast_sound ch2B_vst_chk_3112 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3113 (by omega) (by omega)) else (if h : i < 333830 then checkRangeFast_sound ch2B_vst_chk_3114 (by omega) (by omega) else (if h : i < 333929 then checkRangeFast_sound ch2B_vst_chk_3115 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3116 (by omega) (by omega))))
                  else
                    if h : i < 334532 then
                      (if h : i < 334306 then (if h : i < 334186 then checkRangeFast_sound ch2B_vst_chk_3117 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3118 (by omega) (by omega)) else (if h : i < 334421 then checkRangeFast_sound ch2B_vst_chk_3119 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3120 (by omega) (by omega)))
                    else
                      (if h : i < 334769 then (if h : i < 334618 then checkRangeFast_sound ch2B_vst_chk_3121 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3122 (by omega) (by omega)) else (if h : i < 334908 then checkRangeFast_sound ch2B_vst_chk_3123 (by omega) (by omega) else (if h : i < 335026 then checkRangeFast_sound ch2B_vst_chk_3124 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3125 (by omega) (by omega))))
              else
                if h : i < 337348 then
                  if h : i < 336180 then
                    (if h : i < 335647 then (if h : i < 335406 then (if h : i < 335276 then checkRangeFast_sound ch2B_vst_chk_3126 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3127 (by omega) (by omega)) else (if h : i < 335526 then checkRangeFast_sound ch2B_vst_chk_3128 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3129 (by omega) (by omega))) else (if h : i < 335902 then (if h : i < 335750 then checkRangeFast_sound ch2B_vst_chk_3130 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3131 (by omega) (by omega)) else (if h : i < 336047 then checkRangeFast_sound ch2B_vst_chk_3132 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3133 (by omega) (by omega))))
                  else
                    if h : i < 336671 then
                      (if h : i < 336391 then (if h : i < 336299 then checkRangeFast_sound ch2B_vst_chk_3134 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3135 (by omega) (by omega)) else (if h : i < 336513 then checkRangeFast_sound ch2B_vst_chk_3136 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3137 (by omega) (by omega)))
                    else
                      (if h : i < 336940 then (if h : i < 336818 then checkRangeFast_sound ch2B_vst_chk_3138 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3139 (by omega) (by omega)) else (if h : i < 337089 then checkRangeFast_sound ch2B_vst_chk_3140 (by omega) (by omega) else (if h : i < 337208 then checkRangeFast_sound ch2B_vst_chk_3141 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3142 (by omega) (by omega))))
                else
                  if h : i < 338602 then
                    if h : i < 337893 then
                      (if h : i < 337584 then (if h : i < 337461 then checkRangeFast_sound ch2B_vst_chk_3143 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3144 (by omega) (by omega)) else (if h : i < 337740 then checkRangeFast_sound ch2B_vst_chk_3145 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3146 (by omega) (by omega)))
                    else
                      (if h : i < 338177 then (if h : i < 338013 then checkRangeFast_sound ch2B_vst_chk_3147 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3148 (by omega) (by omega)) else (if h : i < 338334 then checkRangeFast_sound ch2B_vst_chk_3149 (by omega) (by omega) else (if h : i < 338471 then checkRangeFast_sound ch2B_vst_chk_3150 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3151 (by omega) (by omega))))
                  else
                    if h : i < 339071 then
                      (if h : i < 338809 then (if h : i < 338697 then checkRangeFast_sound ch2B_vst_chk_3152 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3153 (by omega) (by omega)) else (if h : i < 338941 then checkRangeFast_sound ch2B_vst_chk_3154 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3155 (by omega) (by omega)))
                    else
                      (if h : i < 339344 then (if h : i < 339221 then checkRangeFast_sound ch2B_vst_chk_3156 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3157 (by omega) (by omega)) else (if h : i < 339506 then checkRangeFast_sound ch2B_vst_chk_3158 (by omega) (by omega) else (if h : i < 339650 then checkRangeFast_sound ch2B_vst_chk_3159 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3160 (by omega) (by omega))))
            else
              if h : i < 344452 then
                if h : i < 342040 then
                  if h : i < 340803 then
                    (if h : i < 340276 then (if h : i < 340049 then (if h : i < 339918 then checkRangeFast_sound ch2B_vst_chk_3161 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3162 (by omega) (by omega)) else (if h : i < 340177 then checkRangeFast_sound ch2B_vst_chk_3163 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3164 (by omega) (by omega))) else (if h : i < 340526 then (if h : i < 340391 then checkRangeFast_sound ch2B_vst_chk_3165 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3166 (by omega) (by omega)) else (if h : i < 340654 then checkRangeFast_sound ch2B_vst_chk_3167 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3168 (by omega) (by omega))))
                  else
                    if h : i < 341354 then
                      (if h : i < 341089 then (if h : i < 340927 then checkRangeFast_sound ch2B_vst_chk_3169 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3170 (by omega) (by omega)) else (if h : i < 341215 then checkRangeFast_sound ch2B_vst_chk_3171 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3172 (by omega) (by omega)))
                    else
                      (if h : i < 341653 then (if h : i < 341511 then checkRangeFast_sound ch2B_vst_chk_3173 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3174 (by omega) (by omega)) else (if h : i < 341796 then checkRangeFast_sound ch2B_vst_chk_3175 (by omega) (by omega) else (if h : i < 341941 then checkRangeFast_sound ch2B_vst_chk_3176 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3177 (by omega) (by omega))))
                else
                  if h : i < 343290 then
                    if h : i < 342583 then
                      (if h : i < 342290 then (if h : i < 342149 then checkRangeFast_sound ch2B_vst_chk_3178 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3179 (by omega) (by omega)) else (if h : i < 342426 then checkRangeFast_sound ch2B_vst_chk_3180 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3181 (by omega) (by omega)))
                    else
                      (if h : i < 342858 then (if h : i < 342703 then checkRangeFast_sound ch2B_vst_chk_3182 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3183 (by omega) (by omega)) else (if h : i < 343001 then checkRangeFast_sound ch2B_vst_chk_3184 (by omega) (by omega) else (if h : i < 343149 then checkRangeFast_sound ch2B_vst_chk_3185 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3186 (by omega) (by omega))))
                  else
                    if h : i < 343840 then
                      (if h : i < 343569 then (if h : i < 343438 then checkRangeFast_sound ch2B_vst_chk_3187 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3188 (by omega) (by omega)) else (if h : i < 343711 then checkRangeFast_sound ch2B_vst_chk_3189 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3190 (by omega) (by omega)))
                    else
                      (if h : i < 344074 then (if h : i < 343968 then checkRangeFast_sound ch2B_vst_chk_3191 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3192 (by omega) (by omega)) else (if h : i < 344181 then checkRangeFast_sound ch2B_vst_chk_3193 (by omega) (by omega) else (if h : i < 344320 then checkRangeFast_sound ch2B_vst_chk_3194 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3195 (by omega) (by omega))))
              else
                if h : i < 346807 then
                  if h : i < 345604 then
                    (if h : i < 345061 then (if h : i < 344771 then (if h : i < 344623 then checkRangeFast_sound ch2B_vst_chk_3196 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3197 (by omega) (by omega)) else (if h : i < 344909 then checkRangeFast_sound ch2B_vst_chk_3198 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3199 (by omega) (by omega))) else (if h : i < 345333 then (if h : i < 345189 then checkRangeFast_sound ch2B_vst_chk_3200 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3201 (by omega) (by omega)) else (if h : i < 345475 then checkRangeFast_sound ch2B_vst_chk_3202 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3203 (by omega) (by omega))))
                  else
                    if h : i < 346178 then
                      (if h : i < 345910 then (if h : i < 345744 then checkRangeFast_sound ch2B_vst_chk_3204 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3205 (by omega) (by omega)) else (if h : i < 346049 then checkRangeFast_sound ch2B_vst_chk_3206 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3207 (by omega) (by omega)))
                    else
                      (if h : i < 346415 then (if h : i < 346279 then checkRangeFast_sound ch2B_vst_chk_3208 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3209 (by omega) (by omega)) else (if h : i < 346547 then checkRangeFast_sound ch2B_vst_chk_3210 (by omega) (by omega) else (if h : i < 346686 then checkRangeFast_sound ch2B_vst_chk_3211 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3212 (by omega) (by omega))))
                else
                  if h : i < 348111 then
                    if h : i < 347397 then
                      (if h : i < 347106 then (if h : i < 346979 then checkRangeFast_sound ch2B_vst_chk_3213 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3214 (by omega) (by omega)) else (if h : i < 347250 then checkRangeFast_sound ch2B_vst_chk_3215 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3216 (by omega) (by omega)))
                    else
                      (if h : i < 347686 then (if h : i < 347545 then checkRangeFast_sound ch2B_vst_chk_3217 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3218 (by omega) (by omega)) else (if h : i < 347831 then checkRangeFast_sound ch2B_vst_chk_3219 (by omega) (by omega) else (if h : i < 347959 then checkRangeFast_sound ch2B_vst_chk_3220 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3221 (by omega) (by omega))))
                  else
                    if h : i < 348630 then
                      (if h : i < 348382 then (if h : i < 348272 then checkRangeFast_sound ch2B_vst_chk_3222 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3223 (by omega) (by omega)) else (if h : i < 348516 then checkRangeFast_sound ch2B_vst_chk_3224 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3225 (by omega) (by omega)))
                    else
                      (if h : i < 348884 then (if h : i < 348742 then checkRangeFast_sound ch2B_vst_chk_3226 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3227 (by omega) (by omega)) else (if h : i < 349026 then checkRangeFast_sound ch2B_vst_chk_3228 (by omega) (by omega) else (if h : i < 349144 then checkRangeFast_sound ch2B_vst_chk_3229 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3230 (by omega) (by omega))))
          else
            if h : i < 359153 then
              if h : i < 354215 then
                if h : i < 351738 then
                  if h : i < 350428 then
                    (if h : i < 349870 then (if h : i < 349582 then (if h : i < 349436 then checkRangeFast_sound ch2B_vst_chk_3231 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3232 (by omega) (by omega)) else (if h : i < 349728 then checkRangeFast_sound ch2B_vst_chk_3233 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3234 (by omega) (by omega))) else (if h : i < 350144 then (if h : i < 350002 then checkRangeFast_sound ch2B_vst_chk_3235 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3236 (by omega) (by omega)) else (if h : i < 350302 then checkRangeFast_sound ch2B_vst_chk_3237 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3238 (by omega) (by omega))))
                  else
                    if h : i < 351030 then
                      (if h : i < 350748 then (if h : i < 350599 then checkRangeFast_sound ch2B_vst_chk_3239 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3240 (by omega) (by omega)) else (if h : i < 350890 then checkRangeFast_sound ch2B_vst_chk_3241 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3242 (by omega) (by omega)))
                    else
                      (if h : i < 351328 then (if h : i < 351194 then checkRangeFast_sound ch2B_vst_chk_3243 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3244 (by omega) (by omega)) else (if h : i < 351452 then checkRangeFast_sound ch2B_vst_chk_3245 (by omega) (by omega) else (if h : i < 351606 then checkRangeFast_sound ch2B_vst_chk_3246 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3247 (by omega) (by omega))))
                else
                  if h : i < 352981 then
                    if h : i < 352302 then
                      (if h : i < 352036 then (if h : i < 351887 then checkRangeFast_sound ch2B_vst_chk_3248 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3249 (by omega) (by omega)) else (if h : i < 352183 then checkRangeFast_sound ch2B_vst_chk_3250 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3251 (by omega) (by omega)))
                    else
                      (if h : i < 352564 then (if h : i < 352437 then checkRangeFast_sound ch2B_vst_chk_3252 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3253 (by omega) (by omega)) else (if h : i < 352691 then checkRangeFast_sound ch2B_vst_chk_3254 (by omega) (by omega) else (if h : i < 352844 then checkRangeFast_sound ch2B_vst_chk_3255 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3256 (by omega) (by omega))))
                  else
                    if h : i < 353534 then
                      (if h : i < 353258 then (if h : i < 353120 then checkRangeFast_sound ch2B_vst_chk_3257 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3258 (by omega) (by omega)) else (if h : i < 353403 then checkRangeFast_sound ch2B_vst_chk_3259 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3260 (by omega) (by omega)))
                    else
                      (if h : i < 353789 then (if h : i < 353659 then checkRangeFast_sound ch2B_vst_chk_3261 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3262 (by omega) (by omega)) else (if h : i < 353919 then checkRangeFast_sound ch2B_vst_chk_3263 (by omega) (by omega) else (if h : i < 354062 then checkRangeFast_sound ch2B_vst_chk_3264 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3265 (by omega) (by omega))))
              else
                if h : i < 356564 then
                  if h : i < 355334 then
                    (if h : i < 354750 then (if h : i < 354464 then (if h : i < 354347 then checkRangeFast_sound ch2B_vst_chk_3266 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3267 (by omega) (by omega)) else (if h : i < 354614 then checkRangeFast_sound ch2B_vst_chk_3268 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3269 (by omega) (by omega))) else (if h : i < 355039 then (if h : i < 354885 then checkRangeFast_sound ch2B_vst_chk_3270 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3271 (by omega) (by omega)) else (if h : i < 355200 then checkRangeFast_sound ch2B_vst_chk_3272 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3273 (by omega) (by omega))))
                  else
                    if h : i < 355920 then
                      (if h : i < 355619 then (if h : i < 355473 then checkRangeFast_sound ch2B_vst_chk_3274 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3275 (by omega) (by omega)) else (if h : i < 355743 then checkRangeFast_sound ch2B_vst_chk_3276 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3277 (by omega) (by omega)))
                    else
                      (if h : i < 356219 then (if h : i < 356080 then checkRangeFast_sound ch2B_vst_chk_3278 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3279 (by omega) (by omega)) else (if h : i < 356323 then checkRangeFast_sound ch2B_vst_chk_3280 (by omega) (by omega) else (if h : i < 356428 then checkRangeFast_sound ch2B_vst_chk_3281 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3282 (by omega) (by omega))))
                else
                  if h : i < 357822 then
                    if h : i < 357128 then
                      (if h : i < 356843 then (if h : i < 356695 then checkRangeFast_sound ch2B_vst_chk_3283 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3284 (by omega) (by omega)) else (if h : i < 356989 then checkRangeFast_sound ch2B_vst_chk_3285 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3286 (by omega) (by omega)))
                    else
                      (if h : i < 357416 then (if h : i < 357279 then checkRangeFast_sound ch2B_vst_chk_3287 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3288 (by omega) (by omega)) else (if h : i < 357546 then checkRangeFast_sound ch2B_vst_chk_3289 (by omega) (by omega) else (if h : i < 357689 then checkRangeFast_sound ch2B_vst_chk_3290 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3291 (by omega) (by omega))))
                  else
                    if h : i < 358435 then
                      (if h : i < 358134 then (if h : i < 357975 then checkRangeFast_sound ch2B_vst_chk_3292 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3293 (by omega) (by omega)) else (if h : i < 358266 then checkRangeFast_sound ch2B_vst_chk_3294 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3295 (by omega) (by omega)))
                    else
                      (if h : i < 358710 then (if h : i < 358566 then checkRangeFast_sound ch2B_vst_chk_3296 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3297 (by omega) (by omega)) else (if h : i < 358853 then checkRangeFast_sound ch2B_vst_chk_3298 (by omega) (by omega) else (if h : i < 359000 then checkRangeFast_sound ch2B_vst_chk_3299 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3300 (by omega) (by omega))))
            else
              if h : i < 364205 then
                if h : i < 361627 then
                  if h : i < 360265 then
                    (if h : i < 359695 then (if h : i < 359422 then (if h : i < 359290 then checkRangeFast_sound ch2B_vst_chk_3301 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3302 (by omega) (by omega)) else (if h : i < 359554 then checkRangeFast_sound ch2B_vst_chk_3303 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3304 (by omega) (by omega))) else (if h : i < 359982 then (if h : i < 359829 then checkRangeFast_sound ch2B_vst_chk_3305 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3306 (by omega) (by omega)) else (if h : i < 360142 then checkRangeFast_sound ch2B_vst_chk_3307 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3308 (by omega) (by omega))))
                  else
                    if h : i < 360861 then
                      (if h : i < 360573 then (if h : i < 360414 then checkRangeFast_sound ch2B_vst_chk_3309 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3310 (by omega) (by omega)) else (if h : i < 360702 then checkRangeFast_sound ch2B_vst_chk_3311 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3312 (by omega) (by omega)))
                    else
                      (if h : i < 361171 then (if h : i < 361005 then checkRangeFast_sound ch2B_vst_chk_3313 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3314 (by omega) (by omega)) else (if h : i < 361322 then checkRangeFast_sound ch2B_vst_chk_3315 (by omega) (by omega) else (if h : i < 361474 then checkRangeFast_sound ch2B_vst_chk_3316 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3317 (by omega) (by omega))))
                else
                  if h : i < 362895 then
                    if h : i < 362228 then
                      (if h : i < 361963 then (if h : i < 361787 then checkRangeFast_sound ch2B_vst_chk_3318 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3319 (by omega) (by omega)) else (if h : i < 362086 then checkRangeFast_sound ch2B_vst_chk_3320 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3321 (by omega) (by omega)))
                    else
                      (if h : i < 362493 then (if h : i < 362351 then checkRangeFast_sound ch2B_vst_chk_3322 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3323 (by omega) (by omega)) else (if h : i < 362628 then checkRangeFast_sound ch2B_vst_chk_3324 (by omega) (by omega) else (if h : i < 362767 then checkRangeFast_sound ch2B_vst_chk_3325 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3326 (by omega) (by omega))))
                  else
                    if h : i < 363459 then
                      (if h : i < 363168 then (if h : i < 363028 then checkRangeFast_sound ch2B_vst_chk_3327 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3328 (by omega) (by omega)) else (if h : i < 363297 then checkRangeFast_sound ch2B_vst_chk_3329 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3330 (by omega) (by omega)))
                    else
                      (if h : i < 363755 then (if h : i < 363607 then checkRangeFast_sound ch2B_vst_chk_3331 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3332 (by omega) (by omega)) else (if h : i < 363889 then checkRangeFast_sound ch2B_vst_chk_3333 (by omega) (by omega) else (if h : i < 364055 then checkRangeFast_sound ch2B_vst_chk_3334 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3335 (by omega) (by omega))))
              else
                if h : i < 366856 then
                  if h : i < 365542 then
                    if h : i < 364808 then
                      (if h : i < 364520 then (if h : i < 364384 then checkRangeFast_sound ch2B_vst_chk_3336 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3337 (by omega) (by omega)) else (if h : i < 364665 then checkRangeFast_sound ch2B_vst_chk_3338 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3339 (by omega) (by omega)))
                    else
                      (if h : i < 365081 then (if h : i < 364946 then checkRangeFast_sound ch2B_vst_chk_3340 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3341 (by omega) (by omega)) else (if h : i < 365249 then checkRangeFast_sound ch2B_vst_chk_3342 (by omega) (by omega) else (if h : i < 365372 then checkRangeFast_sound ch2B_vst_chk_3343 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3344 (by omega) (by omega))))
                  else
                    if h : i < 366149 then
                      (if h : i < 365819 then (if h : i < 365690 then checkRangeFast_sound ch2B_vst_chk_3345 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3346 (by omega) (by omega)) else (if h : i < 365984 then checkRangeFast_sound ch2B_vst_chk_3347 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3348 (by omega) (by omega)))
                    else
                      (if h : i < 366460 then (if h : i < 366303 then checkRangeFast_sound ch2B_vst_chk_3349 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3350 (by omega) (by omega)) else (if h : i < 366603 then checkRangeFast_sound ch2B_vst_chk_3351 (by omega) (by omega) else (if h : i < 366732 then checkRangeFast_sound ch2B_vst_chk_3352 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3353 (by omega) (by omega))))
                else
                  if h : i < 368151 then
                    if h : i < 367420 then
                      (if h : i < 367135 then (if h : i < 366989 then checkRangeFast_sound ch2B_vst_chk_3354 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3355 (by omega) (by omega)) else (if h : i < 367274 then checkRangeFast_sound ch2B_vst_chk_3356 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3357 (by omega) (by omega)))
                    else
                      (if h : i < 367697 then (if h : i < 367546 then checkRangeFast_sound ch2B_vst_chk_3358 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3359 (by omega) (by omega)) else (if h : i < 367848 then checkRangeFast_sound ch2B_vst_chk_3360 (by omega) (by omega) else (if h : i < 368000 then checkRangeFast_sound ch2B_vst_chk_3361 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3362 (by omega) (by omega))))
                  else
                    if h : i < 368731 then
                      (if h : i < 368450 then (if h : i < 368312 then checkRangeFast_sound ch2B_vst_chk_3363 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3364 (by omega) (by omega)) else (if h : i < 368585 then checkRangeFast_sound ch2B_vst_chk_3365 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3366 (by omega) (by omega)))
                    else
                      (if h : i < 369032 then (if h : i < 368879 then checkRangeFast_sound ch2B_vst_chk_3367 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3368 (by omega) (by omega)) else (if h : i < 369182 then checkRangeFast_sound ch2B_vst_chk_3369 (by omega) (by omega) else (if h : i < 369333 then checkRangeFast_sound ch2B_vst_chk_3370 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3371 (by omega) (by omega))))

private theorem ch2B_vst_all_6 : ∀ i, 369486 ≤ i → i < 448776 → (checkVStepAt ch2B_Ns ch2B_Nrcp ch2B_vecs ch2B_stepTbl ch2B_vStep) i = true := fun i hlo hi =>
        if h : i < 408689 then
          if h : i < 388586 then
            if h : i < 379104 then
              if h : i < 374602 then
                if h : i < 371935 then
                  if h : i < 370647 then
                    (if h : i < 370089 then (if h : i < 369780 then (if h : i < 369628 then checkRangeFast_sound ch2B_vst_chk_3372 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3373 (by omega) (by omega)) else (if h : i < 369939 then checkRangeFast_sound ch2B_vst_chk_3374 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3375 (by omega) (by omega))) else (if h : i < 370365 then (if h : i < 370234 then checkRangeFast_sound ch2B_vst_chk_3376 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3377 (by omega) (by omega)) else (if h : i < 370520 then checkRangeFast_sound ch2B_vst_chk_3378 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3379 (by omega) (by omega))))
                  else
                    if h : i < 371203 then
                      (if h : i < 370913 then (if h : i < 370775 then checkRangeFast_sound ch2B_vst_chk_3380 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3381 (by omega) (by omega)) else (if h : i < 371061 then checkRangeFast_sound ch2B_vst_chk_3382 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3383 (by omega) (by omega)))
                    else
                      (if h : i < 371502 then (if h : i < 371364 then checkRangeFast_sound ch2B_vst_chk_3384 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3385 (by omega) (by omega)) else (if h : i < 371661 then checkRangeFast_sound ch2B_vst_chk_3386 (by omega) (by omega) else (if h : i < 371803 then checkRangeFast_sound ch2B_vst_chk_3387 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3388 (by omega) (by omega))))
                else
                  if h : i < 373314 then
                    if h : i < 372538 then
                      (if h : i < 372233 then (if h : i < 372089 then checkRangeFast_sound ch2B_vst_chk_3389 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3390 (by omega) (by omega)) else (if h : i < 372366 then checkRangeFast_sound ch2B_vst_chk_3391 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3392 (by omega) (by omega)))
                    else
                      (if h : i < 372853 then (if h : i < 372705 then checkRangeFast_sound ch2B_vst_chk_3393 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3394 (by omega) (by omega)) else (if h : i < 373013 then checkRangeFast_sound ch2B_vst_chk_3395 (by omega) (by omega) else (if h : i < 373169 then checkRangeFast_sound ch2B_vst_chk_3396 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3397 (by omega) (by omega))))
                  else
                    if h : i < 373884 then
                      (if h : i < 373608 then (if h : i < 373446 then checkRangeFast_sound ch2B_vst_chk_3398 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3399 (by omega) (by omega)) else (if h : i < 373736 then checkRangeFast_sound ch2B_vst_chk_3400 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3401 (by omega) (by omega)))
                    else
                      (if h : i < 374195 then (if h : i < 374016 then checkRangeFast_sound ch2B_vst_chk_3402 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3403 (by omega) (by omega)) else (if h : i < 374315 then checkRangeFast_sound ch2B_vst_chk_3404 (by omega) (by omega) else (if h : i < 374461 then checkRangeFast_sound ch2B_vst_chk_3405 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3406 (by omega) (by omega))))
              else
                if h : i < 377009 then
                  if h : i < 375793 then
                    (if h : i < 375218 then (if h : i < 374902 then (if h : i < 374769 then checkRangeFast_sound ch2B_vst_chk_3407 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3408 (by omega) (by omega)) else (if h : i < 375065 then checkRangeFast_sound ch2B_vst_chk_3409 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3410 (by omega) (by omega))) else (if h : i < 375519 then (if h : i < 375365 then checkRangeFast_sound ch2B_vst_chk_3411 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3412 (by omega) (by omega)) else (if h : i < 375662 then checkRangeFast_sound ch2B_vst_chk_3413 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3414 (by omega) (by omega))))
                  else
                    if h : i < 376380 then
                      (if h : i < 376079 then (if h : i < 375940 then checkRangeFast_sound ch2B_vst_chk_3415 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3416 (by omega) (by omega)) else (if h : i < 376230 then checkRangeFast_sound ch2B_vst_chk_3417 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3418 (by omega) (by omega)))
                    else
                      (if h : i < 376686 then (if h : i < 376526 then checkRangeFast_sound ch2B_vst_chk_3419 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3420 (by omega) (by omega)) else (if h : i < 376802 then checkRangeFast_sound ch2B_vst_chk_3421 (by omega) (by omega) else (if h : i < 376908 then checkRangeFast_sound ch2B_vst_chk_3422 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3423 (by omega) (by omega))))
                else
                  if h : i < 378037 then
                    if h : i < 377473 then
                      (if h : i < 377240 then (if h : i < 377121 then checkRangeFast_sound ch2B_vst_chk_3424 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3425 (by omega) (by omega)) else (if h : i < 377355 then checkRangeFast_sound ch2B_vst_chk_3426 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3427 (by omega) (by omega)))
                    else
                      (if h : i < 377699 then (if h : i < 377594 then checkRangeFast_sound ch2B_vst_chk_3428 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3429 (by omega) (by omega)) else (if h : i < 377796 then checkRangeFast_sound ch2B_vst_chk_3430 (by omega) (by omega) else (if h : i < 377918 then checkRangeFast_sound ch2B_vst_chk_3431 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3432 (by omega) (by omega))))
                  else
                    if h : i < 378520 then
                      (if h : i < 378274 then (if h : i < 378139 then checkRangeFast_sound ch2B_vst_chk_3433 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3434 (by omega) (by omega)) else (if h : i < 378410 then checkRangeFast_sound ch2B_vst_chk_3435 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3436 (by omega) (by omega)))
                    else
                      (if h : i < 378767 then (if h : i < 378647 then checkRangeFast_sound ch2B_vst_chk_3437 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3438 (by omega) (by omega)) else (if h : i < 378882 then checkRangeFast_sound ch2B_vst_chk_3439 (by omega) (by omega) else (if h : i < 378994 then checkRangeFast_sound ch2B_vst_chk_3440 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3441 (by omega) (by omega))))
            else
              if h : i < 383692 then
                if h : i < 381239 then
                  if h : i < 380103 then
                    (if h : i < 379594 then (if h : i < 379338 then (if h : i < 379224 then checkRangeFast_sound ch2B_vst_chk_3442 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3443 (by omega) (by omega)) else (if h : i < 379490 then checkRangeFast_sound ch2B_vst_chk_3444 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3445 (by omega) (by omega))) else (if h : i < 379843 then (if h : i < 379709 then checkRangeFast_sound ch2B_vst_chk_3446 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3447 (by omega) (by omega)) else (if h : i < 379966 then checkRangeFast_sound ch2B_vst_chk_3448 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3449 (by omega) (by omega))))
                  else
                    if h : i < 380608 then
                      (if h : i < 380328 then (if h : i < 380228 then checkRangeFast_sound ch2B_vst_chk_3450 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3451 (by omega) (by omega)) else (if h : i < 380478 then checkRangeFast_sound ch2B_vst_chk_3452 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3453 (by omega) (by omega)))
                    else
                      (if h : i < 380874 then (if h : i < 380739 then checkRangeFast_sound ch2B_vst_chk_3454 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3455 (by omega) (by omega)) else (if h : i < 381021 then checkRangeFast_sound ch2B_vst_chk_3456 (by omega) (by omega) else (if h : i < 381127 then checkRangeFast_sound ch2B_vst_chk_3457 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3458 (by omega) (by omega))))
                else
                  if h : i < 382417 then
                    if h : i < 381758 then
                      (if h : i < 381511 then (if h : i < 381378 then checkRangeFast_sound ch2B_vst_chk_3459 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3460 (by omega) (by omega)) else (if h : i < 381624 then checkRangeFast_sound ch2B_vst_chk_3461 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3462 (by omega) (by omega)))
                    else
                      (if h : i < 382063 then (if h : i < 381904 then checkRangeFast_sound ch2B_vst_chk_3463 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3464 (by omega) (by omega)) else (if h : i < 382159 then checkRangeFast_sound ch2B_vst_chk_3465 (by omega) (by omega) else (if h : i < 382285 then checkRangeFast_sound ch2B_vst_chk_3466 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3467 (by omega) (by omega))))
                  else
                    if h : i < 382990 then
                      (if h : i < 382703 then (if h : i < 382555 then checkRangeFast_sound ch2B_vst_chk_3468 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3469 (by omega) (by omega)) else (if h : i < 382842 then checkRangeFast_sound ch2B_vst_chk_3470 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3471 (by omega) (by omega)))
                    else
                      (if h : i < 383283 then (if h : i < 383138 then checkRangeFast_sound ch2B_vst_chk_3472 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3473 (by omega) (by omega)) else (if h : i < 383417 then checkRangeFast_sound ch2B_vst_chk_3474 (by omega) (by omega) else (if h : i < 383550 then checkRangeFast_sound ch2B_vst_chk_3475 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3476 (by omega) (by omega))))
              else
                if h : i < 386011 then
                  if h : i < 384786 then
                    (if h : i < 384247 then (if h : i < 383963 then (if h : i < 383827 then checkRangeFast_sound ch2B_vst_chk_3477 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3478 (by omega) (by omega)) else (if h : i < 384101 then checkRangeFast_sound ch2B_vst_chk_3479 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3480 (by omega) (by omega))) else (if h : i < 384526 then (if h : i < 384394 then checkRangeFast_sound ch2B_vst_chk_3481 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3482 (by omega) (by omega)) else (if h : i < 384643 then checkRangeFast_sound ch2B_vst_chk_3483 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3484 (by omega) (by omega))))
                  else
                    if h : i < 385330 then
                      (if h : i < 385044 then (if h : i < 384918 then checkRangeFast_sound ch2B_vst_chk_3485 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3486 (by omega) (by omega)) else (if h : i < 385188 then checkRangeFast_sound ch2B_vst_chk_3487 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3488 (by omega) (by omega)))
                    else
                      (if h : i < 385583 then (if h : i < 385457 then checkRangeFast_sound ch2B_vst_chk_3489 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3490 (by omega) (by omega)) else (if h : i < 385724 then checkRangeFast_sound ch2B_vst_chk_3491 (by omega) (by omega) else (if h : i < 385868 then checkRangeFast_sound ch2B_vst_chk_3492 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3493 (by omega) (by omega))))
                else
                  if h : i < 387298 then
                    if h : i < 386586 then
                      (if h : i < 386282 then (if h : i < 386138 then checkRangeFast_sound ch2B_vst_chk_3494 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3495 (by omega) (by omega)) else (if h : i < 386438 then checkRangeFast_sound ch2B_vst_chk_3496 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3497 (by omega) (by omega)))
                    else
                      (if h : i < 386858 then (if h : i < 386721 then checkRangeFast_sound ch2B_vst_chk_3498 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3499 (by omega) (by omega)) else (if h : i < 387007 then checkRangeFast_sound ch2B_vst_chk_3500 (by omega) (by omega) else (if h : i < 387150 then checkRangeFast_sound ch2B_vst_chk_3501 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3502 (by omega) (by omega))))
                  else
                    if h : i < 387865 then
                      (if h : i < 387570 then (if h : i < 387432 then checkRangeFast_sound ch2B_vst_chk_3503 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3504 (by omega) (by omega)) else (if h : i < 387721 then checkRangeFast_sound ch2B_vst_chk_3505 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3506 (by omega) (by omega)))
                    else
                      (if h : i < 388144 then (if h : i < 388007 then checkRangeFast_sound ch2B_vst_chk_3507 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3508 (by omega) (by omega)) else (if h : i < 388290 then checkRangeFast_sound ch2B_vst_chk_3509 (by omega) (by omega) else (if h : i < 388437 then checkRangeFast_sound ch2B_vst_chk_3510 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3511 (by omega) (by omega))))
          else
            if h : i < 398826 then
              if h : i < 393668 then
                if h : i < 391057 then
                  if h : i < 389752 then
                    (if h : i < 389187 then (if h : i < 388880 then (if h : i < 388725 then checkRangeFast_sound ch2B_vst_chk_3512 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3513 (by omega) (by omega)) else (if h : i < 389038 then checkRangeFast_sound ch2B_vst_chk_3514 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3515 (by omega) (by omega))) else (if h : i < 389470 then (if h : i < 389339 then checkRangeFast_sound ch2B_vst_chk_3516 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3517 (by omega) (by omega)) else (if h : i < 389597 then checkRangeFast_sound ch2B_vst_chk_3518 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3519 (by omega) (by omega))))
                  else
                    if h : i < 390320 then
                      (if h : i < 390046 then (if h : i < 389881 then checkRangeFast_sound ch2B_vst_chk_3520 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3521 (by omega) (by omega)) else (if h : i < 390187 then checkRangeFast_sound ch2B_vst_chk_3522 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3523 (by omega) (by omega)))
                    else
                      (if h : i < 390627 then (if h : i < 390481 then checkRangeFast_sound ch2B_vst_chk_3524 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3525 (by omega) (by omega)) else (if h : i < 390782 then checkRangeFast_sound ch2B_vst_chk_3526 (by omega) (by omega) else (if h : i < 390924 then checkRangeFast_sound ch2B_vst_chk_3527 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3528 (by omega) (by omega))))
                else
                  if h : i < 392375 then
                    if h : i < 391675 then
                      (if h : i < 391376 then (if h : i < 391213 then checkRangeFast_sound ch2B_vst_chk_3529 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3530 (by omega) (by omega)) else (if h : i < 391523 then checkRangeFast_sound ch2B_vst_chk_3531 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3532 (by omega) (by omega)))
                    else
                      (if h : i < 391966 then (if h : i < 391808 then checkRangeFast_sound ch2B_vst_chk_3533 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3534 (by omega) (by omega)) else (if h : i < 392105 then checkRangeFast_sound ch2B_vst_chk_3535 (by omega) (by omega) else (if h : i < 392230 then checkRangeFast_sound ch2B_vst_chk_3536 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3537 (by omega) (by omega))))
                  else
                    if h : i < 392944 then
                      (if h : i < 392656 then (if h : i < 392512 then checkRangeFast_sound ch2B_vst_chk_3538 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3539 (by omega) (by omega)) else (if h : i < 392782 then checkRangeFast_sound ch2B_vst_chk_3540 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3541 (by omega) (by omega)))
                    else
                      (if h : i < 393222 then (if h : i < 393086 then checkRangeFast_sound ch2B_vst_chk_3542 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3543 (by omega) (by omega)) else (if h : i < 393366 then checkRangeFast_sound ch2B_vst_chk_3544 (by omega) (by omega) else (if h : i < 393515 then checkRangeFast_sound ch2B_vst_chk_3545 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3546 (by omega) (by omega))))
              else
                if h : i < 396132 then
                  if h : i < 394857 then
                    (if h : i < 394292 then (if h : i < 393966 then (if h : i < 393826 then checkRangeFast_sound ch2B_vst_chk_3547 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3548 (by omega) (by omega)) else (if h : i < 394126 then checkRangeFast_sound ch2B_vst_chk_3549 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3550 (by omega) (by omega))) else (if h : i < 394575 then (if h : i < 394445 then checkRangeFast_sound ch2B_vst_chk_3551 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3552 (by omega) (by omega)) else (if h : i < 394711 then checkRangeFast_sound ch2B_vst_chk_3553 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3554 (by omega) (by omega))))
                  else
                    if h : i < 395396 then
                      (if h : i < 395128 then (if h : i < 394983 then checkRangeFast_sound ch2B_vst_chk_3555 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3556 (by omega) (by omega)) else (if h : i < 395270 then checkRangeFast_sound ch2B_vst_chk_3557 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3558 (by omega) (by omega)))
                    else
                      (if h : i < 395705 then (if h : i < 395559 then checkRangeFast_sound ch2B_vst_chk_3559 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3560 (by omega) (by omega)) else (if h : i < 395845 then checkRangeFast_sound ch2B_vst_chk_3561 (by omega) (by omega) else (if h : i < 395988 then checkRangeFast_sound ch2B_vst_chk_3562 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3563 (by omega) (by omega))))
                else
                  if h : i < 397486 then
                    if h : i < 396778 then
                      (if h : i < 396465 then (if h : i < 396294 then checkRangeFast_sound ch2B_vst_chk_3564 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3565 (by omega) (by omega)) else (if h : i < 396636 then checkRangeFast_sound ch2B_vst_chk_3566 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3567 (by omega) (by omega)))
                    else
                      (if h : i < 397059 then (if h : i < 396899 then checkRangeFast_sound ch2B_vst_chk_3568 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3569 (by omega) (by omega)) else (if h : i < 397212 then checkRangeFast_sound ch2B_vst_chk_3570 (by omega) (by omega) else (if h : i < 397363 then checkRangeFast_sound ch2B_vst_chk_3571 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3572 (by omega) (by omega))))
                  else
                    if h : i < 398072 then
                      (if h : i < 397786 then (if h : i < 397637 then checkRangeFast_sound ch2B_vst_chk_3573 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3574 (by omega) (by omega)) else (if h : i < 397943 then checkRangeFast_sound ch2B_vst_chk_3575 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3576 (by omega) (by omega)))
                    else
                      (if h : i < 398370 then (if h : i < 398215 then checkRangeFast_sound ch2B_vst_chk_3577 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3578 (by omega) (by omega)) else (if h : i < 398519 then checkRangeFast_sound ch2B_vst_chk_3579 (by omega) (by omega) else (if h : i < 398668 then checkRangeFast_sound ch2B_vst_chk_3580 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3581 (by omega) (by omega))))
            else
              if h : i < 403558 then
                if h : i < 401020 then
                  if h : i < 399879 then
                    (if h : i < 399439 then (if h : i < 399143 then (if h : i < 398989 then checkRangeFast_sound ch2B_vst_chk_3582 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3583 (by omega) (by omega)) else (if h : i < 399293 then checkRangeFast_sound ch2B_vst_chk_3584 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3585 (by omega) (by omega))) else (if h : i < 399646 then (if h : i < 399548 then checkRangeFast_sound ch2B_vst_chk_3586 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3587 (by omega) (by omega)) else (if h : i < 399751 then checkRangeFast_sound ch2B_vst_chk_3588 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3589 (by omega) (by omega))))
                  else
                    if h : i < 400356 then
                      (if h : i < 400127 then (if h : i < 399995 then checkRangeFast_sound ch2B_vst_chk_3590 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3591 (by omega) (by omega)) else (if h : i < 400230 then checkRangeFast_sound ch2B_vst_chk_3592 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3593 (by omega) (by omega)))
                    else
                      (if h : i < 400611 then (if h : i < 400506 then checkRangeFast_sound ch2B_vst_chk_3594 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3595 (by omega) (by omega)) else (if h : i < 400771 then checkRangeFast_sound ch2B_vst_chk_3596 (by omega) (by omega) else (if h : i < 400912 then checkRangeFast_sound ch2B_vst_chk_3597 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3598 (by omega) (by omega))))
                else
                  if h : i < 402288 then
                    if h : i < 401595 then
                      (if h : i < 401292 then (if h : i < 401146 then checkRangeFast_sound ch2B_vst_chk_3599 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3600 (by omega) (by omega)) else (if h : i < 401435 then checkRangeFast_sound ch2B_vst_chk_3601 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3602 (by omega) (by omega)))
                    else
                      (if h : i < 401842 then (if h : i < 401701 then checkRangeFast_sound ch2B_vst_chk_3603 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3604 (by omega) (by omega)) else (if h : i < 401999 then checkRangeFast_sound ch2B_vst_chk_3605 (by omega) (by omega) else (if h : i < 402148 then checkRangeFast_sound ch2B_vst_chk_3606 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3607 (by omega) (by omega))))
                  else
                    if h : i < 402794 then
                      (if h : i < 402565 then (if h : i < 402430 then checkRangeFast_sound ch2B_vst_chk_3608 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3609 (by omega) (by omega)) else (if h : i < 402676 then checkRangeFast_sound ch2B_vst_chk_3610 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3611 (by omega) (by omega)))
                    else
                      (if h : i < 403096 then (if h : i < 402945 then checkRangeFast_sound ch2B_vst_chk_3612 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3613 (by omega) (by omega)) else (if h : i < 403254 then checkRangeFast_sound ch2B_vst_chk_3614 (by omega) (by omega) else (if h : i < 403409 then checkRangeFast_sound ch2B_vst_chk_3615 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3616 (by omega) (by omega))))
              else
                if h : i < 406038 then
                  if h : i < 404781 then
                    if h : i < 404086 then
                      (if h : i < 403832 then (if h : i < 403722 then checkRangeFast_sound ch2B_vst_chk_3617 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3618 (by omega) (by omega)) else (if h : i < 403945 then checkRangeFast_sound ch2B_vst_chk_3619 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3620 (by omega) (by omega)))
                    else
                      (if h : i < 404365 then (if h : i < 404218 then checkRangeFast_sound ch2B_vst_chk_3621 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3622 (by omega) (by omega)) else (if h : i < 404512 then checkRangeFast_sound ch2B_vst_chk_3623 (by omega) (by omega) else (if h : i < 404644 then checkRangeFast_sound ch2B_vst_chk_3624 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3625 (by omega) (by omega))))
                  else
                    if h : i < 405359 then
                      (if h : i < 405086 then (if h : i < 404933 then checkRangeFast_sound ch2B_vst_chk_3626 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3627 (by omega) (by omega)) else (if h : i < 405248 then checkRangeFast_sound ch2B_vst_chk_3628 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3629 (by omega) (by omega)))
                    else
                      (if h : i < 405614 then (if h : i < 405467 then checkRangeFast_sound ch2B_vst_chk_3630 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3631 (by omega) (by omega)) else (if h : i < 405759 then checkRangeFast_sound ch2B_vst_chk_3632 (by omega) (by omega) else (if h : i < 405889 then checkRangeFast_sound ch2B_vst_chk_3633 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3634 (by omega) (by omega))))
                else
                  if h : i < 407322 then
                    if h : i < 406638 then
                      (if h : i < 406321 then (if h : i < 406189 then checkRangeFast_sound ch2B_vst_chk_3635 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3636 (by omega) (by omega)) else (if h : i < 406459 then checkRangeFast_sound ch2B_vst_chk_3637 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3638 (by omega) (by omega)))
                    else
                      (if h : i < 406936 then (if h : i < 406779 then checkRangeFast_sound ch2B_vst_chk_3639 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3640 (by omega) (by omega)) else (if h : i < 407062 then checkRangeFast_sound ch2B_vst_chk_3641 (by omega) (by omega) else (if h : i < 407176 then checkRangeFast_sound ch2B_vst_chk_3642 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3643 (by omega) (by omega))))
                  else
                    if h : i < 407913 then
                      (if h : i < 407628 then (if h : i < 407491 then checkRangeFast_sound ch2B_vst_chk_3644 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3645 (by omega) (by omega)) else (if h : i < 407755 then checkRangeFast_sound ch2B_vst_chk_3646 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3647 (by omega) (by omega)))
                    else
                      (if h : i < 408199 then (if h : i < 408048 then checkRangeFast_sound ch2B_vst_chk_3648 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3649 (by omega) (by omega)) else (if h : i < 408352 then checkRangeFast_sound ch2B_vst_chk_3650 (by omega) (by omega) else (if h : i < 408521 then checkRangeFast_sound ch2B_vst_chk_3651 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3652 (by omega) (by omega))))
        else
          if h : i < 429262 then
            if h : i < 418830 then
              if h : i < 413660 then
                if h : i < 411062 then
                  if h : i < 409768 then
                    (if h : i < 409198 then (if h : i < 408926 then (if h : i < 408814 then checkRangeFast_sound ch2B_vst_chk_3653 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3654 (by omega) (by omega)) else (if h : i < 409058 then checkRangeFast_sound ch2B_vst_chk_3655 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3656 (by omega) (by omega))) else (if h : i < 409485 then (if h : i < 409341 then checkRangeFast_sound ch2B_vst_chk_3657 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3658 (by omega) (by omega)) else (if h : i < 409631 then checkRangeFast_sound ch2B_vst_chk_3659 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3660 (by omega) (by omega))))
                  else
                    if h : i < 410366 then
                      (if h : i < 410061 then (if h : i < 409919 then checkRangeFast_sound ch2B_vst_chk_3661 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3662 (by omega) (by omega)) else (if h : i < 410220 then checkRangeFast_sound ch2B_vst_chk_3663 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3664 (by omega) (by omega)))
                    else
                      (if h : i < 410661 then (if h : i < 410503 then checkRangeFast_sound ch2B_vst_chk_3665 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3666 (by omega) (by omega)) else (if h : i < 410812 then checkRangeFast_sound ch2B_vst_chk_3667 (by omega) (by omega) else (if h : i < 410956 then checkRangeFast_sound ch2B_vst_chk_3668 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3669 (by omega) (by omega))))
                else
                  if h : i < 412315 then
                    if h : i < 411593 then
                      (if h : i < 411334 then (if h : i < 411184 then checkRangeFast_sound ch2B_vst_chk_3670 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3671 (by omega) (by omega)) else (if h : i < 411460 then checkRangeFast_sound ch2B_vst_chk_3672 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3673 (by omega) (by omega)))
                    else
                      (if h : i < 411885 then (if h : i < 411732 then checkRangeFast_sound ch2B_vst_chk_3674 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3675 (by omega) (by omega)) else (if h : i < 412031 then checkRangeFast_sound ch2B_vst_chk_3676 (by omega) (by omega) else (if h : i < 412152 then checkRangeFast_sound ch2B_vst_chk_3677 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3678 (by omega) (by omega))))
                  else
                    if h : i < 412938 then
                      (if h : i < 412641 then (if h : i < 412475 then checkRangeFast_sound ch2B_vst_chk_3679 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3680 (by omega) (by omega)) else (if h : i < 412786 then checkRangeFast_sound ch2B_vst_chk_3681 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3682 (by omega) (by omega)))
                    else
                      (if h : i < 413231 then (if h : i < 413065 then checkRangeFast_sound ch2B_vst_chk_3683 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3684 (by omega) (by omega)) else (if h : i < 413378 then checkRangeFast_sound ch2B_vst_chk_3685 (by omega) (by omega) else (if h : i < 413523 then checkRangeFast_sound ch2B_vst_chk_3686 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3687 (by omega) (by omega))))
              else
                if h : i < 416214 then
                  if h : i < 414908 then
                    (if h : i < 414287 then (if h : i < 413977 then (if h : i < 413823 then checkRangeFast_sound ch2B_vst_chk_3688 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3689 (by omega) (by omega)) else (if h : i < 414129 then checkRangeFast_sound ch2B_vst_chk_3690 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3691 (by omega) (by omega))) else (if h : i < 414563 then (if h : i < 414426 then checkRangeFast_sound ch2B_vst_chk_3692 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3693 (by omega) (by omega)) else (if h : i < 414744 then checkRangeFast_sound ch2B_vst_chk_3694 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3695 (by omega) (by omega))))
                  else
                    if h : i < 415516 then
                      (if h : i < 415210 then (if h : i < 415072 then checkRangeFast_sound ch2B_vst_chk_3696 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3697 (by omega) (by omega)) else (if h : i < 415366 then checkRangeFast_sound ch2B_vst_chk_3698 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3699 (by omega) (by omega)))
                    else
                      (if h : i < 415786 then (if h : i < 415644 then checkRangeFast_sound ch2B_vst_chk_3700 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3701 (by omega) (by omega)) else (if h : i < 415935 then checkRangeFast_sound ch2B_vst_chk_3702 (by omega) (by omega) else (if h : i < 416077 then checkRangeFast_sound ch2B_vst_chk_3703 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3704 (by omega) (by omega))))
                else
                  if h : i < 417532 then
                    if h : i < 416764 then
                      (if h : i < 416475 then (if h : i < 416344 then checkRangeFast_sound ch2B_vst_chk_3705 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3706 (by omega) (by omega)) else (if h : i < 416624 then checkRangeFast_sound ch2B_vst_chk_3707 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3708 (by omega) (by omega)))
                    else
                      (if h : i < 417066 then (if h : i < 416914 then checkRangeFast_sound ch2B_vst_chk_3709 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3710 (by omega) (by omega)) else (if h : i < 417216 then checkRangeFast_sound ch2B_vst_chk_3711 (by omega) (by omega) else (if h : i < 417379 then checkRangeFast_sound ch2B_vst_chk_3712 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3713 (by omega) (by omega))))
                  else
                    if h : i < 418085 then
                      (if h : i < 417824 then (if h : i < 417671 then checkRangeFast_sound ch2B_vst_chk_3714 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3715 (by omega) (by omega)) else (if h : i < 417955 then checkRangeFast_sound ch2B_vst_chk_3716 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3717 (by omega) (by omega)))
                    else
                      (if h : i < 418349 then (if h : i < 418215 then checkRangeFast_sound ch2B_vst_chk_3718 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3719 (by omega) (by omega)) else (if h : i < 418513 then checkRangeFast_sound ch2B_vst_chk_3720 (by omega) (by omega) else (if h : i < 418678 then checkRangeFast_sound ch2B_vst_chk_3721 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3722 (by omega) (by omega))))
            else
              if h : i < 423995 then
                if h : i < 421345 then
                  if h : i < 420044 then
                    (if h : i < 419422 then (if h : i < 419125 then (if h : i < 418981 then checkRangeFast_sound ch2B_vst_chk_3723 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3724 (by omega) (by omega)) else (if h : i < 419270 then checkRangeFast_sound ch2B_vst_chk_3725 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3726 (by omega) (by omega))) else (if h : i < 419725 then (if h : i < 419544 then checkRangeFast_sound ch2B_vst_chk_3727 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3728 (by omega) (by omega)) else (if h : i < 419890 then checkRangeFast_sound ch2B_vst_chk_3729 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3730 (by omega) (by omega))))
                  else
                    if h : i < 420636 then
                      (if h : i < 420347 then (if h : i < 420196 then checkRangeFast_sound ch2B_vst_chk_3731 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3732 (by omega) (by omega)) else (if h : i < 420494 then checkRangeFast_sound ch2B_vst_chk_3733 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3734 (by omega) (by omega)))
                    else
                      (if h : i < 420917 then (if h : i < 420769 then checkRangeFast_sound ch2B_vst_chk_3735 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3736 (by omega) (by omega)) else (if h : i < 421063 then checkRangeFast_sound ch2B_vst_chk_3737 (by omega) (by omega) else (if h : i < 421204 then checkRangeFast_sound ch2B_vst_chk_3738 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3739 (by omega) (by omega))))
                else
                  if h : i < 422644 then
                    if h : i < 421915 then
                      (if h : i < 421625 then (if h : i < 421478 then checkRangeFast_sound ch2B_vst_chk_3740 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3741 (by omega) (by omega)) else (if h : i < 421779 then checkRangeFast_sound ch2B_vst_chk_3742 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3743 (by omega) (by omega)))
                    else
                      (if h : i < 422198 then (if h : i < 422071 then checkRangeFast_sound ch2B_vst_chk_3744 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3745 (by omega) (by omega)) else (if h : i < 422347 then checkRangeFast_sound ch2B_vst_chk_3746 (by omega) (by omega) else (if h : i < 422488 then checkRangeFast_sound ch2B_vst_chk_3747 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3748 (by omega) (by omega))))
                  else
                    if h : i < 423235 then
                      (if h : i < 422970 then (if h : i < 422806 then checkRangeFast_sound ch2B_vst_chk_3749 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3750 (by omega) (by omega)) else (if h : i < 423117 then checkRangeFast_sound ch2B_vst_chk_3751 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3752 (by omega) (by omega)))
                    else
                      (if h : i < 423542 then (if h : i < 423388 then checkRangeFast_sound ch2B_vst_chk_3753 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3754 (by omega) (by omega)) else (if h : i < 423693 then checkRangeFast_sound ch2B_vst_chk_3755 (by omega) (by omega) else (if h : i < 423841 then checkRangeFast_sound ch2B_vst_chk_3756 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3757 (by omega) (by omega))))
              else
                if h : i < 426565 then
                  if h : i < 425200 then
                    (if h : i < 424605 then (if h : i < 424279 then (if h : i < 424127 then checkRangeFast_sound ch2B_vst_chk_3758 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3759 (by omega) (by omega)) else (if h : i < 424443 then checkRangeFast_sound ch2B_vst_chk_3760 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3761 (by omega) (by omega))) else (if h : i < 424926 then (if h : i < 424769 then checkRangeFast_sound ch2B_vst_chk_3762 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3763 (by omega) (by omega)) else (if h : i < 425053 then checkRangeFast_sound ch2B_vst_chk_3764 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3765 (by omega) (by omega))))
                  else
                    if h : i < 425795 then
                      (if h : i < 425465 then (if h : i < 425338 then checkRangeFast_sound ch2B_vst_chk_3766 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3767 (by omega) (by omega)) else (if h : i < 425644 then checkRangeFast_sound ch2B_vst_chk_3768 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3769 (by omega) (by omega)))
                    else
                      (if h : i < 426085 then (if h : i < 425948 then checkRangeFast_sound ch2B_vst_chk_3770 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3771 (by omega) (by omega)) else (if h : i < 426235 then checkRangeFast_sound ch2B_vst_chk_3772 (by omega) (by omega) else (if h : i < 426400 then checkRangeFast_sound ch2B_vst_chk_3773 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3774 (by omega) (by omega))))
                else
                  if h : i < 427894 then
                    if h : i < 427168 then
                      (if h : i < 426869 then (if h : i < 426697 then checkRangeFast_sound ch2B_vst_chk_3775 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3776 (by omega) (by omega)) else (if h : i < 427015 then checkRangeFast_sound ch2B_vst_chk_3777 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3778 (by omega) (by omega)))
                    else
                      (if h : i < 427441 then (if h : i < 427307 then checkRangeFast_sound ch2B_vst_chk_3779 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3780 (by omega) (by omega)) else (if h : i < 427600 then checkRangeFast_sound ch2B_vst_chk_3781 (by omega) (by omega) else (if h : i < 427736 then checkRangeFast_sound ch2B_vst_chk_3782 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3783 (by omega) (by omega))))
                  else
                    if h : i < 428507 then
                      (if h : i < 428207 then (if h : i < 428056 then checkRangeFast_sound ch2B_vst_chk_3784 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3785 (by omega) (by omega)) else (if h : i < 428363 then checkRangeFast_sound ch2B_vst_chk_3786 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3787 (by omega) (by omega)))
                    else
                      (if h : i < 428810 then (if h : i < 428673 then checkRangeFast_sound ch2B_vst_chk_3788 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3789 (by omega) (by omega)) else (if h : i < 428943 then checkRangeFast_sound ch2B_vst_chk_3790 (by omega) (by omega) else (if h : i < 429104 then checkRangeFast_sound ch2B_vst_chk_3791 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3792 (by omega) (by omega))))
          else
            if h : i < 439340 then
              if h : i < 434485 then
                if h : i < 431846 then
                  if h : i < 430512 then
                    (if h : i < 429850 then (if h : i < 429550 then (if h : i < 429398 then checkRangeFast_sound ch2B_vst_chk_3793 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3794 (by omega) (by omega)) else (if h : i < 429701 then checkRangeFast_sound ch2B_vst_chk_3795 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3796 (by omega) (by omega))) else (if h : i < 430179 then (if h : i < 430012 then checkRangeFast_sound ch2B_vst_chk_3797 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3798 (by omega) (by omega)) else (if h : i < 430350 then checkRangeFast_sound ch2B_vst_chk_3799 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3800 (by omega) (by omega))))
                  else
                    if h : i < 431122 then
                      (if h : i < 430827 then (if h : i < 430680 then checkRangeFast_sound ch2B_vst_chk_3801 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3802 (by omega) (by omega)) else (if h : i < 430962 then checkRangeFast_sound ch2B_vst_chk_3803 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3804 (by omega) (by omega)))
                    else
                      (if h : i < 431401 then (if h : i < 431270 then checkRangeFast_sound ch2B_vst_chk_3805 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3806 (by omega) (by omega)) else (if h : i < 431553 then checkRangeFast_sound ch2B_vst_chk_3807 (by omega) (by omega) else (if h : i < 431682 then checkRangeFast_sound ch2B_vst_chk_3808 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3809 (by omega) (by omega))))
                else
                  if h : i < 433167 then
                    if h : i < 432376 then
                      (if h : i < 432107 then (if h : i < 431993 then checkRangeFast_sound ch2B_vst_chk_3810 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3811 (by omega) (by omega)) else (if h : i < 432262 then checkRangeFast_sound ch2B_vst_chk_3812 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3813 (by omega) (by omega)))
                    else
                      (if h : i < 432682 then (if h : i < 432523 then checkRangeFast_sound ch2B_vst_chk_3814 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3815 (by omega) (by omega)) else (if h : i < 432826 then checkRangeFast_sound ch2B_vst_chk_3816 (by omega) (by omega) else (if h : i < 433002 then checkRangeFast_sound ch2B_vst_chk_3817 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3818 (by omega) (by omega))))
                  else
                    if h : i < 433749 then
                      (if h : i < 433444 then (if h : i < 433327 then checkRangeFast_sound ch2B_vst_chk_3819 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3820 (by omega) (by omega)) else (if h : i < 433598 then checkRangeFast_sound ch2B_vst_chk_3821 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3822 (by omega) (by omega)))
                    else
                      (if h : i < 434047 then (if h : i < 433888 then checkRangeFast_sound ch2B_vst_chk_3823 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3824 (by omega) (by omega)) else (if h : i < 434207 then checkRangeFast_sound ch2B_vst_chk_3825 (by omega) (by omega) else (if h : i < 434329 then checkRangeFast_sound ch2B_vst_chk_3826 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3827 (by omega) (by omega))))
              else
                if h : i < 437006 then
                  if h : i < 435644 then
                    (if h : i < 435078 then (if h : i < 434783 then (if h : i < 434618 then checkRangeFast_sound ch2B_vst_chk_3828 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3829 (by omega) (by omega)) else (if h : i < 434933 then checkRangeFast_sound ch2B_vst_chk_3830 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3831 (by omega) (by omega))) else (if h : i < 435357 then (if h : i < 435228 then checkRangeFast_sound ch2B_vst_chk_3832 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3833 (by omega) (by omega)) else (if h : i < 435514 then checkRangeFast_sound ch2B_vst_chk_3834 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3835 (by omega) (by omega))))
                  else
                    if h : i < 436240 then
                      (if h : i < 435927 then (if h : i < 435793 then checkRangeFast_sound ch2B_vst_chk_3836 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3837 (by omega) (by omega)) else (if h : i < 436081 then checkRangeFast_sound ch2B_vst_chk_3838 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3839 (by omega) (by omega)))
                    else
                      (if h : i < 436529 then (if h : i < 436400 then checkRangeFast_sound ch2B_vst_chk_3840 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3841 (by omega) (by omega)) else (if h : i < 436703 then checkRangeFast_sound ch2B_vst_chk_3842 (by omega) (by omega) else (if h : i < 436860 then checkRangeFast_sound ch2B_vst_chk_3843 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3844 (by omega) (by omega))))
                else
                  if h : i < 438170 then
                    if h : i < 437535 then
                      (if h : i < 437320 then (if h : i < 437168 then checkRangeFast_sound ch2B_vst_chk_3845 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3846 (by omega) (by omega)) else (if h : i < 437424 then checkRangeFast_sound ch2B_vst_chk_3847 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3848 (by omega) (by omega)))
                    else
                      (if h : i < 437779 then (if h : i < 437649 then checkRangeFast_sound ch2B_vst_chk_3849 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3850 (by omega) (by omega)) else (if h : i < 437917 then checkRangeFast_sound ch2B_vst_chk_3851 (by omega) (by omega) else (if h : i < 438034 then checkRangeFast_sound ch2B_vst_chk_3852 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3853 (by omega) (by omega))))
                  else
                    if h : i < 438684 then
                      (if h : i < 438440 then (if h : i < 438292 then checkRangeFast_sound ch2B_vst_chk_3854 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3855 (by omega) (by omega)) else (if h : i < 438543 then checkRangeFast_sound ch2B_vst_chk_3856 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3857 (by omega) (by omega)))
                    else
                      (if h : i < 438935 then (if h : i < 438826 then checkRangeFast_sound ch2B_vst_chk_3858 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3859 (by omega) (by omega)) else (if h : i < 439071 then checkRangeFast_sound ch2B_vst_chk_3860 (by omega) (by omega) else (if h : i < 439228 then checkRangeFast_sound ch2B_vst_chk_3861 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3862 (by omega) (by omega))))
            else
              if h : i < 444281 then
                if h : i < 441681 then
                  if h : i < 440425 then
                    (if h : i < 439858 then (if h : i < 439617 then (if h : i < 439473 then checkRangeFast_sound ch2B_vst_chk_3863 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3864 (by omega) (by omega)) else (if h : i < 439754 then checkRangeFast_sound ch2B_vst_chk_3865 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3866 (by omega) (by omega))) else (if h : i < 440156 then (if h : i < 440001 then checkRangeFast_sound ch2B_vst_chk_3867 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3868 (by omega) (by omega)) else (if h : i < 440298 then checkRangeFast_sound ch2B_vst_chk_3869 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3870 (by omega) (by omega))))
                  else
                    if h : i < 440986 then
                      (if h : i < 440739 then (if h : i < 440588 then checkRangeFast_sound ch2B_vst_chk_3871 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3872 (by omega) (by omega)) else (if h : i < 440849 then checkRangeFast_sound ch2B_vst_chk_3873 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3874 (by omega) (by omega)))
                    else
                      (if h : i < 441265 then (if h : i < 441122 then checkRangeFast_sound ch2B_vst_chk_3875 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3876 (by omega) (by omega)) else (if h : i < 441394 then checkRangeFast_sound ch2B_vst_chk_3877 (by omega) (by omega) else (if h : i < 441530 then checkRangeFast_sound ch2B_vst_chk_3878 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3879 (by omega) (by omega))))
                else
                  if h : i < 442965 then
                    if h : i < 442247 then
                      (if h : i < 441952 then (if h : i < 441811 then checkRangeFast_sound ch2B_vst_chk_3880 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3881 (by omega) (by omega)) else (if h : i < 442107 then checkRangeFast_sound ch2B_vst_chk_3882 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3883 (by omega) (by omega)))
                    else
                      (if h : i < 442539 then (if h : i < 442396 then checkRangeFast_sound ch2B_vst_chk_3884 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3885 (by omega) (by omega)) else (if h : i < 442690 then checkRangeFast_sound ch2B_vst_chk_3886 (by omega) (by omega) else (if h : i < 442827 then checkRangeFast_sound ch2B_vst_chk_3887 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3888 (by omega) (by omega))))
                  else
                    if h : i < 443554 then
                      (if h : i < 443247 then (if h : i < 443113 then checkRangeFast_sound ch2B_vst_chk_3889 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3890 (by omega) (by omega)) else (if h : i < 443403 then checkRangeFast_sound ch2B_vst_chk_3891 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3892 (by omega) (by omega)))
                    else
                      (if h : i < 443833 then (if h : i < 443695 then checkRangeFast_sound ch2B_vst_chk_3893 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3894 (by omega) (by omega)) else (if h : i < 443984 then checkRangeFast_sound ch2B_vst_chk_3895 (by omega) (by omega) else (if h : i < 444136 then checkRangeFast_sound ch2B_vst_chk_3896 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3897 (by omega) (by omega))))
              else
                if h : i < 446465 then
                  if h : i < 445481 then
                    if h : i < 444897 then
                      (if h : i < 444589 then (if h : i < 444426 then checkRangeFast_sound ch2B_vst_chk_3898 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3899 (by omega) (by omega)) else (if h : i < 444742 then checkRangeFast_sound ch2B_vst_chk_3900 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3901 (by omega) (by omega)))
                    else
                      (if h : i < 445182 then (if h : i < 445040 then checkRangeFast_sound ch2B_vst_chk_3902 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3903 (by omega) (by omega)) else (if h : i < 445282 then checkRangeFast_sound ch2B_vst_chk_3904 (by omega) (by omega) else (if h : i < 445380 then checkRangeFast_sound ch2B_vst_chk_3905 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3906 (by omega) (by omega))))
                  else
                    if h : i < 445894 then
                      (if h : i < 445680 then (if h : i < 445571 then checkRangeFast_sound ch2B_vst_chk_3907 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3908 (by omega) (by omega)) else (if h : i < 445790 then checkRangeFast_sound ch2B_vst_chk_3909 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3910 (by omega) (by omega)))
                    else
                      (if h : i < 446116 then (if h : i < 445991 then checkRangeFast_sound ch2B_vst_chk_3911 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3912 (by omega) (by omega)) else (if h : i < 446210 then checkRangeFast_sound ch2B_vst_chk_3913 (by omega) (by omega) else (if h : i < 446328 then checkRangeFast_sound ch2B_vst_chk_3914 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3915 (by omega) (by omega))))
                else
                  if h : i < 447536 then
                    if h : i < 446934 then
                      (if h : i < 446655 then (if h : i < 446586 then checkRangeFast_sound ch2B_vst_chk_3916 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3917 (by omega) (by omega)) else (if h : i < 446795 then checkRangeFast_sound ch2B_vst_chk_3918 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3919 (by omega) (by omega)))
                    else
                      (if h : i < 447179 then (if h : i < 447076 then checkRangeFast_sound ch2B_vst_chk_3920 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3921 (by omega) (by omega)) else (if h : i < 447267 then checkRangeFast_sound ch2B_vst_chk_3922 (by omega) (by omega) else (if h : i < 447398 then checkRangeFast_sound ch2B_vst_chk_3923 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3924 (by omega) (by omega))))
                  else
                    if h : i < 448084 then
                      (if h : i < 447837 then (if h : i < 447677 then checkRangeFast_sound ch2B_vst_chk_3925 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3926 (by omega) (by omega)) else (if h : i < 447960 then checkRangeFast_sound ch2B_vst_chk_3927 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3928 (by omega) (by omega)))
                    else
                      (if h : i < 448331 then (if h : i < 448188 then checkRangeFast_sound ch2B_vst_chk_3929 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3930 (by omega) (by omega)) else (if h : i < 448488 then checkRangeFast_sound ch2B_vst_chk_3931 (by omega) (by omega) else (if h : i < 448626 then checkRangeFast_sound ch2B_vst_chk_3932 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3933 (by omega) (by omega))))

private theorem ch2B_vst_all_7 : ∀ i, 448776 ≤ i → i < 526145 → (checkVStepAt ch2B_Ns ch2B_Nrcp ch2B_vecs ch2B_stepTbl ch2B_vStep) i = true := fun i hlo hi =>
        if h : i < 487845 then
          if h : i < 468763 then
            if h : i < 458427 then
              if h : i < 453518 then
                if h : i < 451087 then
                  if h : i < 449857 then
                    (if h : i < 449275 then (if h : i < 449062 then (if h : i < 448919 then checkRangeFast_sound ch2B_vst_chk_3934 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3935 (by omega) (by omega)) else (if h : i < 449180 then checkRangeFast_sound ch2B_vst_chk_3936 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3937 (by omega) (by omega))) else (if h : i < 449572 then (if h : i < 449424 then checkRangeFast_sound ch2B_vst_chk_3938 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3939 (by omega) (by omega)) else (if h : i < 449718 then checkRangeFast_sound ch2B_vst_chk_3940 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3941 (by omega) (by omega))))
                  else
                    if h : i < 450418 then
                      (if h : i < 450135 then (if h : i < 449995 then checkRangeFast_sound ch2B_vst_chk_3942 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3943 (by omega) (by omega)) else (if h : i < 450277 then checkRangeFast_sound ch2B_vst_chk_3944 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3945 (by omega) (by omega)))
                    else
                      (if h : i < 450649 then (if h : i < 450543 then checkRangeFast_sound ch2B_vst_chk_3946 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3947 (by omega) (by omega)) else (if h : i < 450799 then checkRangeFast_sound ch2B_vst_chk_3948 (by omega) (by omega) else (if h : i < 450952 then checkRangeFast_sound ch2B_vst_chk_3949 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3950 (by omega) (by omega))))
                else
                  if h : i < 452277 then
                    if h : i < 451645 then
                      (if h : i < 451366 then (if h : i < 451226 then checkRangeFast_sound ch2B_vst_chk_3951 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3952 (by omega) (by omega)) else (if h : i < 451504 then checkRangeFast_sound ch2B_vst_chk_3953 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3954 (by omega) (by omega)))
                    else
                      (if h : i < 451916 then (if h : i < 451786 then checkRangeFast_sound ch2B_vst_chk_3955 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3956 (by omega) (by omega)) else (if h : i < 452047 then checkRangeFast_sound ch2B_vst_chk_3957 (by omega) (by omega) else (if h : i < 452135 then checkRangeFast_sound ch2B_vst_chk_3958 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3959 (by omega) (by omega))))
                  else
                    if h : i < 452801 then
                      (if h : i < 452542 then (if h : i < 452419 then checkRangeFast_sound ch2B_vst_chk_3960 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3961 (by omega) (by omega)) else (if h : i < 452674 then checkRangeFast_sound ch2B_vst_chk_3962 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3963 (by omega) (by omega)))
                    else
                      (if h : i < 453072 then (if h : i < 452943 then checkRangeFast_sound ch2B_vst_chk_3964 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3965 (by omega) (by omega)) else (if h : i < 453209 then checkRangeFast_sound ch2B_vst_chk_3966 (by omega) (by omega) else (if h : i < 453365 then checkRangeFast_sound ch2B_vst_chk_3967 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3968 (by omega) (by omega))))
              else
                if h : i < 455871 then
                  if h : i < 454562 then
                    (if h : i < 454044 then (if h : i < 453769 then (if h : i < 453657 then checkRangeFast_sound ch2B_vst_chk_3969 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3970 (by omega) (by omega)) else (if h : i < 453900 then checkRangeFast_sound ch2B_vst_chk_3971 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3972 (by omega) (by omega))) else (if h : i < 454290 then (if h : i < 454168 then checkRangeFast_sound ch2B_vst_chk_3973 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3974 (by omega) (by omega)) else (if h : i < 454426 then checkRangeFast_sound ch2B_vst_chk_3975 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3976 (by omega) (by omega))))
                  else
                    if h : i < 455151 then
                      (if h : i < 454850 then (if h : i < 454709 then checkRangeFast_sound ch2B_vst_chk_3977 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3978 (by omega) (by omega)) else (if h : i < 454997 then checkRangeFast_sound ch2B_vst_chk_3979 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3980 (by omega) (by omega)))
                    else
                      (if h : i < 455437 then (if h : i < 455288 then checkRangeFast_sound ch2B_vst_chk_3981 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3982 (by omega) (by omega)) else (if h : i < 455575 then checkRangeFast_sound ch2B_vst_chk_3983 (by omega) (by omega) else (if h : i < 455739 then checkRangeFast_sound ch2B_vst_chk_3984 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3985 (by omega) (by omega))))
                else
                  if h : i < 457176 then
                    if h : i < 456439 then
                      (if h : i < 456135 then (if h : i < 456012 then checkRangeFast_sound ch2B_vst_chk_3986 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3987 (by omega) (by omega)) else (if h : i < 456286 then checkRangeFast_sound ch2B_vst_chk_3988 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3989 (by omega) (by omega)))
                    else
                      (if h : i < 456725 then (if h : i < 456579 then checkRangeFast_sound ch2B_vst_chk_3990 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3991 (by omega) (by omega)) else (if h : i < 456877 then checkRangeFast_sound ch2B_vst_chk_3992 (by omega) (by omega) else (if h : i < 457035 then checkRangeFast_sound ch2B_vst_chk_3993 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3994 (by omega) (by omega))))
                  else
                    if h : i < 457764 then
                      (if h : i < 457479 then (if h : i < 457322 then checkRangeFast_sound ch2B_vst_chk_3995 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3996 (by omega) (by omega)) else (if h : i < 457643 then checkRangeFast_sound ch2B_vst_chk_3997 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_3998 (by omega) (by omega)))
                    else
                      (if h : i < 458044 then (if h : i < 457894 then checkRangeFast_sound ch2B_vst_chk_3999 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4000 (by omega) (by omega)) else (if h : i < 458179 then checkRangeFast_sound ch2B_vst_chk_4001 (by omega) (by omega) else (if h : i < 458306 then checkRangeFast_sound ch2B_vst_chk_4002 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4003 (by omega) (by omega))))
            else
              if h : i < 463595 then
                if h : i < 460900 then
                  if h : i < 459641 then
                    (if h : i < 459034 then (if h : i < 458726 then (if h : i < 458572 then checkRangeFast_sound ch2B_vst_chk_4004 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4005 (by omega) (by omega)) else (if h : i < 458864 then checkRangeFast_sound ch2B_vst_chk_4006 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4007 (by omega) (by omega))) else (if h : i < 459344 then (if h : i < 459195 then checkRangeFast_sound ch2B_vst_chk_4008 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4009 (by omega) (by omega)) else (if h : i < 459463 then checkRangeFast_sound ch2B_vst_chk_4010 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4011 (by omega) (by omega))))
                  else
                    if h : i < 460168 then
                      (if h : i < 459930 then (if h : i < 459791 then checkRangeFast_sound ch2B_vst_chk_4012 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4013 (by omega) (by omega)) else (if h : i < 460062 then checkRangeFast_sound ch2B_vst_chk_4014 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4015 (by omega) (by omega)))
                    else
                      (if h : i < 460451 then (if h : i < 460299 then checkRangeFast_sound ch2B_vst_chk_4016 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4017 (by omega) (by omega)) else (if h : i < 460615 then checkRangeFast_sound ch2B_vst_chk_4018 (by omega) (by omega) else (if h : i < 460757 then checkRangeFast_sound ch2B_vst_chk_4019 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4020 (by omega) (by omega))))
                else
                  if h : i < 462246 then
                    if h : i < 461487 then
                      (if h : i < 461202 then (if h : i < 461057 then checkRangeFast_sound ch2B_vst_chk_4021 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4022 (by omega) (by omega)) else (if h : i < 461351 then checkRangeFast_sound ch2B_vst_chk_4023 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4024 (by omega) (by omega)))
                    else
                      (if h : i < 461807 then (if h : i < 461645 then checkRangeFast_sound ch2B_vst_chk_4025 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4026 (by omega) (by omega)) else (if h : i < 461960 then checkRangeFast_sound ch2B_vst_chk_4027 (by omega) (by omega) else (if h : i < 462106 then checkRangeFast_sound ch2B_vst_chk_4028 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4029 (by omega) (by omega))))
                  else
                    if h : i < 462848 then
                      (if h : i < 462517 then (if h : i < 462388 then checkRangeFast_sound ch2B_vst_chk_4030 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4031 (by omega) (by omega)) else (if h : i < 462695 then checkRangeFast_sound ch2B_vst_chk_4032 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4033 (by omega) (by omega)))
                    else
                      (if h : i < 463159 then (if h : i < 463016 then checkRangeFast_sound ch2B_vst_chk_4034 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4035 (by omega) (by omega)) else (if h : i < 463311 then checkRangeFast_sound ch2B_vst_chk_4036 (by omega) (by omega) else (if h : i < 463440 then checkRangeFast_sound ch2B_vst_chk_4037 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4038 (by omega) (by omega))))
              else
                if h : i < 466111 then
                  if h : i < 464766 then
                    (if h : i < 464194 then (if h : i < 463886 then (if h : i < 463756 then checkRangeFast_sound ch2B_vst_chk_4039 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4040 (by omega) (by omega)) else (if h : i < 464058 then checkRangeFast_sound ch2B_vst_chk_4041 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4042 (by omega) (by omega))) else (if h : i < 464503 then (if h : i < 464361 then checkRangeFast_sound ch2B_vst_chk_4043 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4044 (by omega) (by omega)) else (if h : i < 464645 then checkRangeFast_sound ch2B_vst_chk_4045 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4046 (by omega) (by omega))))
                  else
                    if h : i < 465367 then
                      (if h : i < 465088 then (if h : i < 464934 then checkRangeFast_sound ch2B_vst_chk_4047 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4048 (by omega) (by omega)) else (if h : i < 465229 then checkRangeFast_sound ch2B_vst_chk_4049 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4050 (by omega) (by omega)))
                    else
                      (if h : i < 465640 then (if h : i < 465492 then checkRangeFast_sound ch2B_vst_chk_4051 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4052 (by omega) (by omega)) else (if h : i < 465797 then checkRangeFast_sound ch2B_vst_chk_4053 (by omega) (by omega) else (if h : i < 465934 then checkRangeFast_sound ch2B_vst_chk_4054 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4055 (by omega) (by omega))))
                else
                  if h : i < 467449 then
                    if h : i < 466700 then
                      (if h : i < 466405 then (if h : i < 466272 then checkRangeFast_sound ch2B_vst_chk_4056 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4057 (by omega) (by omega)) else (if h : i < 466548 then checkRangeFast_sound ch2B_vst_chk_4058 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4059 (by omega) (by omega)))
                    else
                      (if h : i < 467021 then (if h : i < 466849 then checkRangeFast_sound ch2B_vst_chk_4060 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4061 (by omega) (by omega)) else (if h : i < 467149 then checkRangeFast_sound ch2B_vst_chk_4062 (by omega) (by omega) else (if h : i < 467297 then checkRangeFast_sound ch2B_vst_chk_4063 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4064 (by omega) (by omega))))
                  else
                    if h : i < 468018 then
                      (if h : i < 467734 then (if h : i < 467602 then checkRangeFast_sound ch2B_vst_chk_4065 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4066 (by omega) (by omega)) else (if h : i < 467887 then checkRangeFast_sound ch2B_vst_chk_4067 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4068 (by omega) (by omega)))
                    else
                      (if h : i < 468326 then (if h : i < 468187 then checkRangeFast_sound ch2B_vst_chk_4069 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4070 (by omega) (by omega)) else (if h : i < 468474 then checkRangeFast_sound ch2B_vst_chk_4071 (by omega) (by omega) else (if h : i < 468611 then checkRangeFast_sound ch2B_vst_chk_4072 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4073 (by omega) (by omega))))
          else
            if h : i < 479123 then
              if h : i < 473985 then
                if h : i < 471293 then
                  if h : i < 469940 then
                    (if h : i < 469358 then (if h : i < 469057 then (if h : i < 468915 then checkRangeFast_sound ch2B_vst_chk_4074 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4075 (by omega) (by omega)) else (if h : i < 469191 then checkRangeFast_sound ch2B_vst_chk_4076 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4077 (by omega) (by omega))) else (if h : i < 469658 then (if h : i < 469504 then checkRangeFast_sound ch2B_vst_chk_4078 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4079 (by omega) (by omega)) else (if h : i < 469785 then checkRangeFast_sound ch2B_vst_chk_4080 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4081 (by omega) (by omega))))
                  else
                    if h : i < 470543 then
                      (if h : i < 470241 then (if h : i < 470093 then checkRangeFast_sound ch2B_vst_chk_4082 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4083 (by omega) (by omega)) else (if h : i < 470395 then checkRangeFast_sound ch2B_vst_chk_4084 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4085 (by omega) (by omega)))
                    else
                      (if h : i < 470861 then (if h : i < 470705 then checkRangeFast_sound ch2B_vst_chk_4086 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4087 (by omega) (by omega)) else (if h : i < 470995 then checkRangeFast_sound ch2B_vst_chk_4088 (by omega) (by omega) else (if h : i < 471151 then checkRangeFast_sound ch2B_vst_chk_4089 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4090 (by omega) (by omega))))
                else
                  if h : i < 472638 then
                    if h : i < 471887 then
                      (if h : i < 471588 then (if h : i < 471446 then checkRangeFast_sound ch2B_vst_chk_4091 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4092 (by omega) (by omega)) else (if h : i < 471737 then checkRangeFast_sound ch2B_vst_chk_4093 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4094 (by omega) (by omega)))
                    else
                      (if h : i < 472170 then (if h : i < 472039 then checkRangeFast_sound ch2B_vst_chk_4095 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4096 (by omega) (by omega)) else (if h : i < 472342 then checkRangeFast_sound ch2B_vst_chk_4097 (by omega) (by omega) else (if h : i < 472494 then checkRangeFast_sound ch2B_vst_chk_4098 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4099 (by omega) (by omega))))
                  else
                    if h : i < 473223 then
                      (if h : i < 472947 then (if h : i < 472784 then checkRangeFast_sound ch2B_vst_chk_4100 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4101 (by omega) (by omega)) else (if h : i < 473071 then checkRangeFast_sound ch2B_vst_chk_4102 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4103 (by omega) (by omega)))
                    else
                      (if h : i < 473517 then (if h : i < 473364 then checkRangeFast_sound ch2B_vst_chk_4104 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4105 (by omega) (by omega)) else (if h : i < 473686 then checkRangeFast_sound ch2B_vst_chk_4106 (by omega) (by omega) else (if h : i < 473829 then checkRangeFast_sound ch2B_vst_chk_4107 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4108 (by omega) (by omega))))
              else
                if h : i < 476437 then
                  if h : i < 475113 then
                    (if h : i < 474540 then (if h : i < 474282 then (if h : i < 474138 then checkRangeFast_sound ch2B_vst_chk_4109 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4110 (by omega) (by omega)) else (if h : i < 474415 then checkRangeFast_sound ch2B_vst_chk_4111 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4112 (by omega) (by omega))) else (if h : i < 474804 then (if h : i < 474676 then checkRangeFast_sound ch2B_vst_chk_4113 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4114 (by omega) (by omega)) else (if h : i < 474950 then checkRangeFast_sound ch2B_vst_chk_4115 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4116 (by omega) (by omega))))
                  else
                    if h : i < 475732 then
                      (if h : i < 475409 then (if h : i < 475240 then checkRangeFast_sound ch2B_vst_chk_4117 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4118 (by omega) (by omega)) else (if h : i < 475580 then checkRangeFast_sound ch2B_vst_chk_4119 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4120 (by omega) (by omega)))
                    else
                      (if h : i < 476025 then (if h : i < 475874 then checkRangeFast_sound ch2B_vst_chk_4121 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4122 (by omega) (by omega)) else (if h : i < 476151 then checkRangeFast_sound ch2B_vst_chk_4123 (by omega) (by omega) else (if h : i < 476313 then checkRangeFast_sound ch2B_vst_chk_4124 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4125 (by omega) (by omega))))
                else
                  if h : i < 477773 then
                    if h : i < 477036 then
                      (if h : i < 476752 then (if h : i < 476597 then checkRangeFast_sound ch2B_vst_chk_4126 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4127 (by omega) (by omega)) else (if h : i < 476886 then checkRangeFast_sound ch2B_vst_chk_4128 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4129 (by omega) (by omega)))
                    else
                      (if h : i < 477314 then (if h : i < 477190 then checkRangeFast_sound ch2B_vst_chk_4130 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4131 (by omega) (by omega)) else (if h : i < 477483 then checkRangeFast_sound ch2B_vst_chk_4132 (by omega) (by omega) else (if h : i < 477638 then checkRangeFast_sound ch2B_vst_chk_4133 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4134 (by omega) (by omega))))
                  else
                    if h : i < 478350 then
                      (if h : i < 478074 then (if h : i < 477930 then checkRangeFast_sound ch2B_vst_chk_4135 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4136 (by omega) (by omega)) else (if h : i < 478204 then checkRangeFast_sound ch2B_vst_chk_4137 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4138 (by omega) (by omega)))
                    else
                      (if h : i < 478651 then (if h : i < 478499 then checkRangeFast_sound ch2B_vst_chk_4139 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4140 (by omega) (by omega)) else (if h : i < 478805 then checkRangeFast_sound ch2B_vst_chk_4141 (by omega) (by omega) else (if h : i < 478970 then checkRangeFast_sound ch2B_vst_chk_4142 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4143 (by omega) (by omega))))
            else
              if h : i < 483535 then
                if h : i < 481293 then
                  if h : i < 480142 then
                    (if h : i < 479690 then (if h : i < 479424 then (if h : i < 479274 then checkRangeFast_sound ch2B_vst_chk_4144 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4145 (by omega) (by omega)) else (if h : i < 479593 then checkRangeFast_sound ch2B_vst_chk_4146 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4147 (by omega) (by omega))) else (if h : i < 479887 then (if h : i < 479777 then checkRangeFast_sound ch2B_vst_chk_4148 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4149 (by omega) (by omega)) else (if h : i < 480030 then checkRangeFast_sound ch2B_vst_chk_4150 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4151 (by omega) (by omega))))
                  else
                    if h : i < 480649 then
                      (if h : i < 480384 then (if h : i < 480275 then checkRangeFast_sound ch2B_vst_chk_4152 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4153 (by omega) (by omega)) else (if h : i < 480535 then checkRangeFast_sound ch2B_vst_chk_4154 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4155 (by omega) (by omega)))
                    else
                      (if h : i < 480909 then (if h : i < 480770 then checkRangeFast_sound ch2B_vst_chk_4156 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4157 (by omega) (by omega)) else (if h : i < 481044 then checkRangeFast_sound ch2B_vst_chk_4158 (by omega) (by omega) else (if h : i < 481146 then checkRangeFast_sound ch2B_vst_chk_4159 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4160 (by omega) (by omega))))
                else
                  if h : i < 482697 then
                    if h : i < 481943 then
                      (if h : i < 481588 then (if h : i < 481451 then checkRangeFast_sound ch2B_vst_chk_4161 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4162 (by omega) (by omega)) else (if h : i < 481792 then checkRangeFast_sound ch2B_vst_chk_4163 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4164 (by omega) (by omega)))
                    else
                      (if h : i < 482293 then (if h : i < 482132 then checkRangeFast_sound ch2B_vst_chk_4165 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4166 (by omega) (by omega)) else (if h : i < 482431 then checkRangeFast_sound ch2B_vst_chk_4167 (by omega) (by omega) else (if h : i < 482572 then checkRangeFast_sound ch2B_vst_chk_4168 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4169 (by omega) (by omega))))
                  else
                    if h : i < 483078 then
                      (if h : i < 482894 then (if h : i < 482797 then checkRangeFast_sound ch2B_vst_chk_4170 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4171 (by omega) (by omega)) else (if h : i < 482978 then checkRangeFast_sound ch2B_vst_chk_4172 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4173 (by omega) (by omega)))
                    else
                      (if h : i < 483274 then (if h : i < 483176 then checkRangeFast_sound ch2B_vst_chk_4174 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4175 (by omega) (by omega)) else (if h : i < 483354 then checkRangeFast_sound ch2B_vst_chk_4176 (by omega) (by omega) else (if h : i < 483440 then checkRangeFast_sound ch2B_vst_chk_4177 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4178 (by omega) (by omega))))
              else
                if h : i < 485859 then
                  if h : i < 484562 then
                    if h : i < 483970 then
                      (if h : i < 483756 then (if h : i < 483642 then checkRangeFast_sound ch2B_vst_chk_4179 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4180 (by omega) (by omega)) else (if h : i < 483852 then checkRangeFast_sound ch2B_vst_chk_4181 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4182 (by omega) (by omega)))
                    else
                      (if h : i < 484204 then (if h : i < 484095 then checkRangeFast_sound ch2B_vst_chk_4183 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4184 (by omega) (by omega)) else (if h : i < 484319 then checkRangeFast_sound ch2B_vst_chk_4185 (by omega) (by omega) else (if h : i < 484411 then checkRangeFast_sound ch2B_vst_chk_4186 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4187 (by omega) (by omega))))
                  else
                    if h : i < 485106 then
                      (if h : i < 484869 then (if h : i < 484698 then checkRangeFast_sound ch2B_vst_chk_4188 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4189 (by omega) (by omega)) else (if h : i < 484995 then checkRangeFast_sound ch2B_vst_chk_4190 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4191 (by omega) (by omega)))
                    else
                      (if h : i < 485432 then (if h : i < 485286 then checkRangeFast_sound ch2B_vst_chk_4192 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4193 (by omega) (by omega)) else (if h : i < 485557 then checkRangeFast_sound ch2B_vst_chk_4194 (by omega) (by omega) else (if h : i < 485695 then checkRangeFast_sound ch2B_vst_chk_4195 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4196 (by omega) (by omega))))
                else
                  if h : i < 486759 then
                    if h : i < 486246 then
                      (if h : i < 486082 then (if h : i < 486001 then checkRangeFast_sound ch2B_vst_chk_4197 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4198 (by omega) (by omega)) else (if h : i < 486160 then checkRangeFast_sound ch2B_vst_chk_4199 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4200 (by omega) (by omega)))
                    else
                      (if h : i < 486445 then (if h : i < 486344 then checkRangeFast_sound ch2B_vst_chk_4201 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4202 (by omega) (by omega)) else (if h : i < 486551 then checkRangeFast_sound ch2B_vst_chk_4203 (by omega) (by omega) else (if h : i < 486664 then checkRangeFast_sound ch2B_vst_chk_4204 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4205 (by omega) (by omega))))
                  else
                    if h : i < 487206 then
                      (if h : i < 486984 then (if h : i < 486877 then checkRangeFast_sound ch2B_vst_chk_4206 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4207 (by omega) (by omega)) else (if h : i < 487085 then checkRangeFast_sound ch2B_vst_chk_4208 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4209 (by omega) (by omega)))
                    else
                      (if h : i < 487443 then (if h : i < 487332 then checkRangeFast_sound ch2B_vst_chk_4210 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4211 (by omega) (by omega)) else (if h : i < 487546 then checkRangeFast_sound ch2B_vst_chk_4212 (by omega) (by omega) else (if h : i < 487689 then checkRangeFast_sound ch2B_vst_chk_4213 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4214 (by omega) (by omega))))
        else
          if h : i < 506661 then
            if h : i < 497253 then
              if h : i < 492517 then
                if h : i < 490087 then
                  if h : i < 488849 then
                    (if h : i < 488323 then (if h : i < 488101 then (if h : i < 487983 then checkRangeFast_sound ch2B_vst_chk_4215 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4216 (by omega) (by omega)) else (if h : i < 488204 then checkRangeFast_sound ch2B_vst_chk_4217 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4218 (by omega) (by omega))) else (if h : i < 488567 then (if h : i < 488458 then checkRangeFast_sound ch2B_vst_chk_4219 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4220 (by omega) (by omega)) else (if h : i < 488716 then checkRangeFast_sound ch2B_vst_chk_4221 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4222 (by omega) (by omega))))
                  else
                    if h : i < 489389 then
                      (if h : i < 489118 then (if h : i < 488955 then checkRangeFast_sound ch2B_vst_chk_4223 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4224 (by omega) (by omega)) else (if h : i < 489259 then checkRangeFast_sound ch2B_vst_chk_4225 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4226 (by omega) (by omega)))
                    else
                      (if h : i < 489665 then (if h : i < 489541 then checkRangeFast_sound ch2B_vst_chk_4227 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4228 (by omega) (by omega)) else (if h : i < 489822 then checkRangeFast_sound ch2B_vst_chk_4229 (by omega) (by omega) else (if h : i < 489949 then checkRangeFast_sound ch2B_vst_chk_4230 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4231 (by omega) (by omega))))
                else
                  if h : i < 491343 then
                    if h : i < 490631 then
                      (if h : i < 490345 then (if h : i < 490232 then checkRangeFast_sound ch2B_vst_chk_4232 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4233 (by omega) (by omega)) else (if h : i < 490500 then checkRangeFast_sound ch2B_vst_chk_4234 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4235 (by omega) (by omega)))
                    else
                      (if h : i < 490908 then (if h : i < 490779 then checkRangeFast_sound ch2B_vst_chk_4236 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4237 (by omega) (by omega)) else (if h : i < 491057 then checkRangeFast_sound ch2B_vst_chk_4238 (by omega) (by omega) else (if h : i < 491206 then checkRangeFast_sound ch2B_vst_chk_4239 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4240 (by omega) (by omega))))
                  else
                    if h : i < 491929 then
                      (if h : i < 491616 then (if h : i < 491481 then checkRangeFast_sound ch2B_vst_chk_4241 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4242 (by omega) (by omega)) else (if h : i < 491763 then checkRangeFast_sound ch2B_vst_chk_4243 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4244 (by omega) (by omega)))
                    else
                      (if h : i < 492200 then (if h : i < 492087 then checkRangeFast_sound ch2B_vst_chk_4245 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4246 (by omega) (by omega)) else (if h : i < 492303 then checkRangeFast_sound ch2B_vst_chk_4247 (by omega) (by omega) else (if h : i < 492424 then checkRangeFast_sound ch2B_vst_chk_4248 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4249 (by omega) (by omega))))
              else
                if h : i < 494609 then
                  if h : i < 493427 then
                    (if h : i < 492981 then (if h : i < 492757 then (if h : i < 492645 then checkRangeFast_sound ch2B_vst_chk_4250 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4251 (by omega) (by omega)) else (if h : i < 492881 then checkRangeFast_sound ch2B_vst_chk_4252 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4253 (by omega) (by omega))) else (if h : i < 493228 then (if h : i < 493091 then checkRangeFast_sound ch2B_vst_chk_4254 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4255 (by omega) (by omega)) else (if h : i < 493327 then checkRangeFast_sound ch2B_vst_chk_4256 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4257 (by omega) (by omega))))
                  else
                    if h : i < 493965 then
                      (if h : i < 493690 then (if h : i < 493563 then checkRangeFast_sound ch2B_vst_chk_4258 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4259 (by omega) (by omega)) else (if h : i < 493830 then checkRangeFast_sound ch2B_vst_chk_4260 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4261 (by omega) (by omega)))
                    else
                      (if h : i < 494206 then (if h : i < 494092 then checkRangeFast_sound ch2B_vst_chk_4262 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4263 (by omega) (by omega)) else (if h : i < 494328 then checkRangeFast_sound ch2B_vst_chk_4264 (by omega) (by omega) else (if h : i < 494462 then checkRangeFast_sound ch2B_vst_chk_4265 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4266 (by omega) (by omega))))
                else
                  if h : i < 495992 then
                    if h : i < 495184 then
                      (if h : i < 494883 then (if h : i < 494751 then checkRangeFast_sound ch2B_vst_chk_4267 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4268 (by omega) (by omega)) else (if h : i < 495051 then checkRangeFast_sound ch2B_vst_chk_4269 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4270 (by omega) (by omega)))
                    else
                      (if h : i < 495473 then (if h : i < 495339 then checkRangeFast_sound ch2B_vst_chk_4271 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4272 (by omega) (by omega)) else (if h : i < 495645 then checkRangeFast_sound ch2B_vst_chk_4273 (by omega) (by omega) else (if h : i < 495821 then checkRangeFast_sound ch2B_vst_chk_4274 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4275 (by omega) (by omega))))
                  else
                    if h : i < 496574 then
                      (if h : i < 496307 then (if h : i < 496134 then checkRangeFast_sound ch2B_vst_chk_4276 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4277 (by omega) (by omega)) else (if h : i < 496434 then checkRangeFast_sound ch2B_vst_chk_4278 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4279 (by omega) (by omega)))
                    else
                      (if h : i < 496861 then (if h : i < 496710 then checkRangeFast_sound ch2B_vst_chk_4280 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4281 (by omega) (by omega)) else (if h : i < 496995 then checkRangeFast_sound ch2B_vst_chk_4282 (by omega) (by omega) else (if h : i < 497148 then checkRangeFast_sound ch2B_vst_chk_4283 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4284 (by omega) (by omega))))
            else
              if h : i < 502085 then
                if h : i < 499589 then
                  if h : i < 498258 then
                    (if h : i < 497738 then (if h : i < 497508 then (if h : i < 497384 then checkRangeFast_sound ch2B_vst_chk_4285 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4286 (by omega) (by omega)) else (if h : i < 497621 then checkRangeFast_sound ch2B_vst_chk_4287 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4288 (by omega) (by omega))) else (if h : i < 497991 then (if h : i < 497869 then checkRangeFast_sound ch2B_vst_chk_4289 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4290 (by omega) (by omega)) else (if h : i < 498114 then checkRangeFast_sound ch2B_vst_chk_4291 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4292 (by omega) (by omega))))
                  else
                    if h : i < 498918 then
                      (if h : i < 498595 then (if h : i < 498427 then checkRangeFast_sound ch2B_vst_chk_4293 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4294 (by omega) (by omega)) else (if h : i < 498765 then checkRangeFast_sound ch2B_vst_chk_4295 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4296 (by omega) (by omega)))
                    else
                      (if h : i < 499207 then (if h : i < 499065 then checkRangeFast_sound ch2B_vst_chk_4297 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4298 (by omega) (by omega)) else (if h : i < 499349 then checkRangeFast_sound ch2B_vst_chk_4299 (by omega) (by omega) else (if h : i < 499459 then checkRangeFast_sound ch2B_vst_chk_4300 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4301 (by omega) (by omega))))
                else
                  if h : i < 500694 then
                    if h : i < 500032 then
                      (if h : i < 499805 then (if h : i < 499689 then checkRangeFast_sound ch2B_vst_chk_4302 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4303 (by omega) (by omega)) else (if h : i < 499918 then checkRangeFast_sound ch2B_vst_chk_4304 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4305 (by omega) (by omega)))
                    else
                      (if h : i < 500305 then (if h : i < 500158 then checkRangeFast_sound ch2B_vst_chk_4306 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4307 (by omega) (by omega)) else (if h : i < 500403 then checkRangeFast_sound ch2B_vst_chk_4308 (by omega) (by omega) else (if h : i < 500567 then checkRangeFast_sound ch2B_vst_chk_4309 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4310 (by omega) (by omega))))
                  else
                    if h : i < 501303 then
                      (if h : i < 500974 then (if h : i < 500813 then checkRangeFast_sound ch2B_vst_chk_4311 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4312 (by omega) (by omega)) else (if h : i < 501119 then checkRangeFast_sound ch2B_vst_chk_4313 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4314 (by omega) (by omega)))
                    else
                      (if h : i < 501629 then (if h : i < 501475 then checkRangeFast_sound ch2B_vst_chk_4315 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4316 (by omega) (by omega)) else (if h : i < 501772 then checkRangeFast_sound ch2B_vst_chk_4317 (by omega) (by omega) else (if h : i < 501925 then checkRangeFast_sound ch2B_vst_chk_4318 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4319 (by omega) (by omega))))
              else
                if h : i < 504324 then
                  if h : i < 502977 then
                    (if h : i < 502480 then (if h : i < 502283 then (if h : i < 502198 then checkRangeFast_sound ch2B_vst_chk_4320 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4321 (by omega) (by omega)) else (if h : i < 502377 then checkRangeFast_sound ch2B_vst_chk_4322 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4323 (by omega) (by omega))) else (if h : i < 502718 then (if h : i < 502591 then checkRangeFast_sound ch2B_vst_chk_4324 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4325 (by omega) (by omega)) else (if h : i < 502855 then checkRangeFast_sound ch2B_vst_chk_4326 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4327 (by omega) (by omega))))
                  else
                    if h : i < 503552 then
                      (if h : i < 503227 then (if h : i < 503112 then checkRangeFast_sound ch2B_vst_chk_4328 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4329 (by omega) (by omega)) else (if h : i < 503382 then checkRangeFast_sound ch2B_vst_chk_4330 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4331 (by omega) (by omega)))
                    else
                      (if h : i < 503869 then (if h : i < 503700 then checkRangeFast_sound ch2B_vst_chk_4332 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4333 (by omega) (by omega)) else (if h : i < 504026 then checkRangeFast_sound ch2B_vst_chk_4334 (by omega) (by omega) else (if h : i < 504181 then checkRangeFast_sound ch2B_vst_chk_4335 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4336 (by omega) (by omega))))
                else
                  if h : i < 505498 then
                    if h : i < 504794 then
                      (if h : i < 504550 then (if h : i < 504435 then checkRangeFast_sound ch2B_vst_chk_4337 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4338 (by omega) (by omega)) else (if h : i < 504675 then checkRangeFast_sound ch2B_vst_chk_4339 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4340 (by omega) (by omega)))
                    else
                      (if h : i < 505085 then (if h : i < 504946 then checkRangeFast_sound ch2B_vst_chk_4341 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4342 (by omega) (by omega)) else (if h : i < 505224 then checkRangeFast_sound ch2B_vst_chk_4343 (by omega) (by omega) else (if h : i < 505372 then checkRangeFast_sound ch2B_vst_chk_4344 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4345 (by omega) (by omega))))
                  else
                    if h : i < 505954 then
                      (if h : i < 505703 then (if h : i < 505597 then checkRangeFast_sound ch2B_vst_chk_4346 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4347 (by omega) (by omega)) else (if h : i < 505817 then checkRangeFast_sound ch2B_vst_chk_4348 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4349 (by omega) (by omega)))
                    else
                      (if h : i < 506225 then (if h : i < 506073 then checkRangeFast_sound ch2B_vst_chk_4350 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4351 (by omega) (by omega)) else (if h : i < 506374 then checkRangeFast_sound ch2B_vst_chk_4352 (by omega) (by omega) else (if h : i < 506517 then checkRangeFast_sound ch2B_vst_chk_4353 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4354 (by omega) (by omega))))
          else
            if h : i < 516132 then
              if h : i < 511227 then
                if h : i < 508951 then
                  if h : i < 507976 then
                    (if h : i < 507319 then (if h : i < 506979 then (if h : i < 506827 then checkRangeFast_sound ch2B_vst_chk_4355 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4356 (by omega) (by omega)) else (if h : i < 507140 then checkRangeFast_sound ch2B_vst_chk_4357 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4358 (by omega) (by omega))) else (if h : i < 507663 then (if h : i < 507506 then checkRangeFast_sound ch2B_vst_chk_4359 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4360 (by omega) (by omega)) else (if h : i < 507810 then checkRangeFast_sound ch2B_vst_chk_4361 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4362 (by omega) (by omega))))
                  else
                    if h : i < 508426 then
                      (if h : i < 508189 then (if h : i < 508095 then checkRangeFast_sound ch2B_vst_chk_4363 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4364 (by omega) (by omega)) else (if h : i < 508292 then checkRangeFast_sound ch2B_vst_chk_4365 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4366 (by omega) (by omega)))
                    else
                      (if h : i < 508646 then (if h : i < 508540 then checkRangeFast_sound ch2B_vst_chk_4367 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4368 (by omega) (by omega)) else (if h : i < 508744 then checkRangeFast_sound ch2B_vst_chk_4369 (by omega) (by omega) else (if h : i < 508855 then checkRangeFast_sound ch2B_vst_chk_4370 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4371 (by omega) (by omega))))
                else
                  if h : i < 510029 then
                    if h : i < 509452 then
                      (if h : i < 509199 then (if h : i < 509062 then checkRangeFast_sound ch2B_vst_chk_4372 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4373 (by omega) (by omega)) else (if h : i < 509341 then checkRangeFast_sound ch2B_vst_chk_4374 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4375 (by omega) (by omega)))
                    else
                      (if h : i < 509658 then (if h : i < 509557 then checkRangeFast_sound ch2B_vst_chk_4376 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4377 (by omega) (by omega)) else (if h : i < 509768 then checkRangeFast_sound ch2B_vst_chk_4378 (by omega) (by omega) else (if h : i < 509881 then checkRangeFast_sound ch2B_vst_chk_4379 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4380 (by omega) (by omega))))
                  else
                    if h : i < 510613 then
                      (if h : i < 510317 then (if h : i < 510170 then checkRangeFast_sound ch2B_vst_chk_4381 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4382 (by omega) (by omega)) else (if h : i < 510465 then checkRangeFast_sound ch2B_vst_chk_4383 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4384 (by omega) (by omega)))
                    else
                      (if h : i < 510896 then (if h : i < 510771 then checkRangeFast_sound ch2B_vst_chk_4385 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4386 (by omega) (by omega)) else (if h : i < 510998 then checkRangeFast_sound ch2B_vst_chk_4387 (by omega) (by omega) else (if h : i < 511107 then checkRangeFast_sound ch2B_vst_chk_4388 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4389 (by omega) (by omega))))
              else
                if h : i < 513612 then
                  if h : i < 512484 then
                    (if h : i < 511832 then (if h : i < 511527 then (if h : i < 511359 then checkRangeFast_sound ch2B_vst_chk_4390 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4391 (by omega) (by omega)) else (if h : i < 511684 then checkRangeFast_sound ch2B_vst_chk_4392 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4393 (by omega) (by omega))) else (if h : i < 512129 then (if h : i < 511975 then checkRangeFast_sound ch2B_vst_chk_4394 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4395 (by omega) (by omega)) else (if h : i < 512332 then checkRangeFast_sound ch2B_vst_chk_4396 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4397 (by omega) (by omega))))
                  else
                    if h : i < 512987 then
                      (if h : i < 512774 then (if h : i < 512633 then checkRangeFast_sound ch2B_vst_chk_4398 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4399 (by omega) (by omega)) else (if h : i < 512893 then checkRangeFast_sound ch2B_vst_chk_4400 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4401 (by omega) (by omega)))
                    else
                      (if h : i < 513219 then (if h : i < 513104 then checkRangeFast_sound ch2B_vst_chk_4402 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4403 (by omega) (by omega)) else (if h : i < 513338 then checkRangeFast_sound ch2B_vst_chk_4404 (by omega) (by omega) else (if h : i < 513463 then checkRangeFast_sound ch2B_vst_chk_4405 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4406 (by omega) (by omega))))
                else
                  if h : i < 514986 then
                    if h : i < 514188 then
                      (if h : i < 513895 then (if h : i < 513749 then checkRangeFast_sound ch2B_vst_chk_4407 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4408 (by omega) (by omega)) else (if h : i < 514043 then checkRangeFast_sound ch2B_vst_chk_4409 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4410 (by omega) (by omega)))
                    else
                      (if h : i < 514571 then (if h : i < 514378 then checkRangeFast_sound ch2B_vst_chk_4411 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4412 (by omega) (by omega)) else (if h : i < 514717 then checkRangeFast_sound ch2B_vst_chk_4413 (by omega) (by omega) else (if h : i < 514870 then checkRangeFast_sound ch2B_vst_chk_4414 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4415 (by omega) (by omega))))
                  else
                    if h : i < 515436 then
                      (if h : i < 515207 then (if h : i < 515104 then checkRangeFast_sound ch2B_vst_chk_4416 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4417 (by omega) (by omega)) else (if h : i < 515322 then checkRangeFast_sound ch2B_vst_chk_4418 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4419 (by omega) (by omega)))
                    else
                      (if h : i < 515690 then (if h : i < 515552 then checkRangeFast_sound ch2B_vst_chk_4420 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4421 (by omega) (by omega)) else (if h : i < 515836 then checkRangeFast_sound ch2B_vst_chk_4422 (by omega) (by omega) else (if h : i < 515980 then checkRangeFast_sound ch2B_vst_chk_4423 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4424 (by omega) (by omega))))
            else
              if h : i < 521132 then
                if h : i < 518609 then
                  if h : i < 517279 then
                    (if h : i < 516792 then (if h : i < 516465 then (if h : i < 516281 then checkRangeFast_sound ch2B_vst_chk_4425 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4426 (by omega) (by omega)) else (if h : i < 516661 then checkRangeFast_sound ch2B_vst_chk_4427 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4428 (by omega) (by omega))) else (if h : i < 517047 then (if h : i < 516937 then checkRangeFast_sound ch2B_vst_chk_4429 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4430 (by omega) (by omega)) else (if h : i < 517154 then checkRangeFast_sound ch2B_vst_chk_4431 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4432 (by omega) (by omega))))
                  else
                    if h : i < 517829 then
                      (if h : i < 517536 then (if h : i < 517410 then checkRangeFast_sound ch2B_vst_chk_4433 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4434 (by omega) (by omega)) else (if h : i < 517676 then checkRangeFast_sound ch2B_vst_chk_4435 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4436 (by omega) (by omega)))
                    else
                      (if h : i < 518118 then (if h : i < 517973 then checkRangeFast_sound ch2B_vst_chk_4437 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4438 (by omega) (by omega)) else (if h : i < 518294 then checkRangeFast_sound ch2B_vst_chk_4439 (by omega) (by omega) else (if h : i < 518471 then checkRangeFast_sound ch2B_vst_chk_4440 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4441 (by omega) (by omega))))
                else
                  if h : i < 519826 then
                    if h : i < 519131 then
                      (if h : i < 518876 then (if h : i < 518732 then checkRangeFast_sound ch2B_vst_chk_4442 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4443 (by omega) (by omega)) else (if h : i < 519002 then checkRangeFast_sound ch2B_vst_chk_4444 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4445 (by omega) (by omega)))
                    else
                      (if h : i < 519407 then (if h : i < 519280 then checkRangeFast_sound ch2B_vst_chk_4446 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4447 (by omega) (by omega)) else (if h : i < 519569 then checkRangeFast_sound ch2B_vst_chk_4448 (by omega) (by omega) else (if h : i < 519701 then checkRangeFast_sound ch2B_vst_chk_4449 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4450 (by omega) (by omega))))
                  else
                    if h : i < 520407 then
                      (if h : i < 520122 then (if h : i < 519968 then checkRangeFast_sound ch2B_vst_chk_4451 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4452 (by omega) (by omega)) else (if h : i < 520256 then checkRangeFast_sound ch2B_vst_chk_4453 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4454 (by omega) (by omega)))
                    else
                      (if h : i < 520668 then (if h : i < 520553 then checkRangeFast_sound ch2B_vst_chk_4455 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4456 (by omega) (by omega)) else (if h : i < 520805 then checkRangeFast_sound ch2B_vst_chk_4457 (by omega) (by omega) else (if h : i < 520965 then checkRangeFast_sound ch2B_vst_chk_4458 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4459 (by omega) (by omega))))
              else
                if h : i < 523647 then
                  if h : i < 522373 then
                    if h : i < 521666 then
                      (if h : i < 521392 then (if h : i < 521259 then checkRangeFast_sound ch2B_vst_chk_4460 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4461 (by omega) (by omega)) else (if h : i < 521533 then checkRangeFast_sound ch2B_vst_chk_4462 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4463 (by omega) (by omega)))
                    else
                      (if h : i < 521960 then (if h : i < 521818 then checkRangeFast_sound ch2B_vst_chk_4464 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4465 (by omega) (by omega)) else (if h : i < 522076 then checkRangeFast_sound ch2B_vst_chk_4466 (by omega) (by omega) else (if h : i < 522214 then checkRangeFast_sound ch2B_vst_chk_4467 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4468 (by omega) (by omega))))
                  else
                    if h : i < 522943 then
                      (if h : i < 522651 then (if h : i < 522505 then checkRangeFast_sound ch2B_vst_chk_4469 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4470 (by omega) (by omega)) else (if h : i < 522814 then checkRangeFast_sound ch2B_vst_chk_4471 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4472 (by omega) (by omega)))
                    else
                      (if h : i < 523230 then (if h : i < 523098 then checkRangeFast_sound ch2B_vst_chk_4473 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4474 (by omega) (by omega)) else (if h : i < 523380 then checkRangeFast_sound ch2B_vst_chk_4475 (by omega) (by omega) else (if h : i < 523527 then checkRangeFast_sound ch2B_vst_chk_4476 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4477 (by omega) (by omega))))
                else
                  if h : i < 524920 then
                    if h : i < 524239 then
                      (if h : i < 523952 then (if h : i < 523792 then checkRangeFast_sound ch2B_vst_chk_4478 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4479 (by omega) (by omega)) else (if h : i < 524081 then checkRangeFast_sound ch2B_vst_chk_4480 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4481 (by omega) (by omega)))
                    else
                      (if h : i < 524478 then (if h : i < 524374 then checkRangeFast_sound ch2B_vst_chk_4482 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4483 (by omega) (by omega)) else (if h : i < 524622 then checkRangeFast_sound ch2B_vst_chk_4484 (by omega) (by omega) else (if h : i < 524775 then checkRangeFast_sound ch2B_vst_chk_4485 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4486 (by omega) (by omega))))
                  else
                    if h : i < 525415 then
                      (if h : i < 525164 then (if h : i < 525038 then checkRangeFast_sound ch2B_vst_chk_4487 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4488 (by omega) (by omega)) else (if h : i < 525291 then checkRangeFast_sound ch2B_vst_chk_4489 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4490 (by omega) (by omega)))
                    else
                      (if h : i < 525698 then (if h : i < 525559 then checkRangeFast_sound ch2B_vst_chk_4491 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4492 (by omega) (by omega)) else (if h : i < 525853 then checkRangeFast_sound ch2B_vst_chk_4493 (by omega) (by omega) else (if h : i < 525982 then checkRangeFast_sound ch2B_vst_chk_4494 (by omega) (by omega) else checkRangeFast_sound ch2B_vst_chk_4495 (by omega) (by omega))))

private theorem ch2B_vst_all : ∀ i < 526145, (checkVStepAt ch2B_Ns ch2B_Nrcp ch2B_vecs ch2B_stepTbl ch2B_vStep) i = true := fun i hi =>
  if h1 : i < 230283 then
    if h2 : i < 102859 then
      if h3 : i < 55834 then ch2B_vst_all_0 i h3 else ch2B_vst_all_1 i (by omega) h2
    else
      if h3 : i < 166630 then ch2B_vst_all_2 i (by omega) h3 else ch2B_vst_all_3 i (by omega) h1
  else
    if h2 : i < 369486 then
      if h3 : i < 296365 then ch2B_vst_all_4 i (by omega) h3 else ch2B_vst_all_5 i (by omega) h2
    else
      if h3 : i < 448776 then ch2B_vst_all_6 i (by omega) h3 else ch2B_vst_all_7 i (by omega) hi

private theorem ch2B_pe_all_0 : ∀ i < 50880, (checkPEdgeByVStepAt ch2B_Mv ch2B_pools ch2B_vStep ch2B_peByP1) i = true := fun i hi =>
      if h : i < 26763 then
        if h : i < 13894 then
          if h : i < 7369 then
            if h : i < 4244 then
              if h : i < 2400 then
                if h : i < 1285 then
                  (if h : i < 723 then (if h : i < 419 then (if h : i < 196 then checkRangeFast_sound ch2B_pe_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1 (by omega) (by omega)) else (if h : i < 591 then checkRangeFast_sound ch2B_pe_chk_2 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_3 (by omega) (by omega))) else (if h : i < 1019 then (if h : i < 882 then checkRangeFast_sound ch2B_pe_chk_4 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_5 (by omega) (by omega)) else (if h : i < 1181 then checkRangeFast_sound ch2B_pe_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_7 (by omega) (by omega))))
                else
                  if h : i < 1821 then
                    (if h : i < 1574 then (if h : i < 1415 then checkRangeFast_sound ch2B_pe_chk_8 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_9 (by omega) (by omega)) else (if h : i < 1679 then checkRangeFast_sound ch2B_pe_chk_10 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_11 (by omega) (by omega)))
                  else
                    (if h : i < 2077 then (if h : i < 1942 then checkRangeFast_sound ch2B_pe_chk_12 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_13 (by omega) (by omega)) else (if h : i < 2201 then checkRangeFast_sound ch2B_pe_chk_14 (by omega) (by omega) else (if h : i < 2289 then checkRangeFast_sound ch2B_pe_chk_15 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_16 (by omega) (by omega))))
              else
                if h : i < 3300 then
                  (if h : i < 2868 then (if h : i < 2690 then (if h : i < 2564 then checkRangeFast_sound ch2B_pe_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_18 (by omega) (by omega)) else (if h : i < 2772 then checkRangeFast_sound ch2B_pe_chk_19 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_20 (by omega) (by omega))) else (if h : i < 3129 then (if h : i < 3030 then checkRangeFast_sound ch2B_pe_chk_21 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_22 (by omega) (by omega)) else (if h : i < 3217 then checkRangeFast_sound ch2B_pe_chk_23 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_24 (by omega) (by omega))))
                else
                  if h : i < 3739 then
                    (if h : i < 3549 then (if h : i < 3393 then checkRangeFast_sound ch2B_pe_chk_25 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_26 (by omega) (by omega)) else (if h : i < 3643 then checkRangeFast_sound ch2B_pe_chk_27 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_28 (by omega) (by omega)))
                  else
                    (if h : i < 3891 then (if h : i < 3811 then checkRangeFast_sound ch2B_pe_chk_29 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_30 (by omega) (by omega)) else (if h : i < 4008 then checkRangeFast_sound ch2B_pe_chk_31 (by omega) (by omega) else (if h : i < 4138 then checkRangeFast_sound ch2B_pe_chk_32 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_33 (by omega) (by omega))))
            else
              if h : i < 5763 then
                if h : i < 4938 then
                  (if h : i < 4559 then (if h : i < 4384 then (if h : i < 4326 then checkRangeFast_sound ch2B_pe_chk_34 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_35 (by omega) (by omega)) else (if h : i < 4460 then checkRangeFast_sound ch2B_pe_chk_36 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_37 (by omega) (by omega))) else (if h : i < 4799 then (if h : i < 4715 then checkRangeFast_sound ch2B_pe_chk_38 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_39 (by omega) (by omega)) else (if h : i < 4882 then checkRangeFast_sound ch2B_pe_chk_40 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_41 (by omega) (by omega))))
                else
                  if h : i < 5339 then
                    (if h : i < 5087 then (if h : i < 5005 then checkRangeFast_sound ch2B_pe_chk_42 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_43 (by omega) (by omega)) else (if h : i < 5191 then checkRangeFast_sound ch2B_pe_chk_44 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_45 (by omega) (by omega)))
                  else
                    (if h : i < 5545 then (if h : i < 5470 then checkRangeFast_sound ch2B_pe_chk_46 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_47 (by omega) (by omega)) else (if h : i < 5604 then checkRangeFast_sound ch2B_pe_chk_48 (by omega) (by omega) else (if h : i < 5680 then checkRangeFast_sound ch2B_pe_chk_49 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_50 (by omega) (by omega))))
              else
                if h : i < 6479 then
                  (if h : i < 6183 then (if h : i < 6021 then (if h : i < 5867 then checkRangeFast_sound ch2B_pe_chk_51 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_52 (by omega) (by omega)) else (if h : i < 6124 then checkRangeFast_sound ch2B_pe_chk_53 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_54 (by omega) (by omega))) else (if h : i < 6317 then (if h : i < 6245 then checkRangeFast_sound ch2B_pe_chk_55 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_56 (by omega) (by omega)) else (if h : i < 6400 then checkRangeFast_sound ch2B_pe_chk_57 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_58 (by omega) (by omega))))
                else
                  if h : i < 6889 then
                    (if h : i < 6717 then (if h : i < 6570 then checkRangeFast_sound ch2B_pe_chk_59 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_60 (by omega) (by omega)) else (if h : i < 6818 then checkRangeFast_sound ch2B_pe_chk_61 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_62 (by omega) (by omega)))
                  else
                    (if h : i < 7065 then (if h : i < 6985 then checkRangeFast_sound ch2B_pe_chk_63 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_64 (by omega) (by omega)) else (if h : i < 7134 then checkRangeFast_sound ch2B_pe_chk_65 (by omega) (by omega) else (if h : i < 7224 then checkRangeFast_sound ch2B_pe_chk_66 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_67 (by omega) (by omega))))
          else
            if h : i < 10395 then
              if h : i < 8906 then
                if h : i < 8134 then
                  (if h : i < 7715 then (if h : i < 7555 then (if h : i < 7463 then checkRangeFast_sound ch2B_pe_chk_68 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_69 (by omega) (by omega)) else (if h : i < 7644 then checkRangeFast_sound ch2B_pe_chk_70 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_71 (by omega) (by omega))) else (if h : i < 7896 then (if h : i < 7790 then checkRangeFast_sound ch2B_pe_chk_72 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_73 (by omega) (by omega)) else (if h : i < 8047 then checkRangeFast_sound ch2B_pe_chk_74 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_75 (by omega) (by omega))))
                else
                  if h : i < 8431 then
                    (if h : i < 8281 then (if h : i < 8214 then checkRangeFast_sound ch2B_pe_chk_76 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_77 (by omega) (by omega)) else (if h : i < 8352 then checkRangeFast_sound ch2B_pe_chk_78 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_79 (by omega) (by omega)))
                  else
                    (if h : i < 8678 then (if h : i < 8556 then checkRangeFast_sound ch2B_pe_chk_80 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_81 (by omega) (by omega)) else (if h : i < 8762 then checkRangeFast_sound ch2B_pe_chk_82 (by omega) (by omega) else (if h : i < 8829 then checkRangeFast_sound ch2B_pe_chk_83 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_84 (by omega) (by omega))))
              else
                if h : i < 9618 then
                  (if h : i < 9294 then (if h : i < 9102 then (if h : i < 8992 then checkRangeFast_sound ch2B_pe_chk_85 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_86 (by omega) (by omega)) else (if h : i < 9228 then checkRangeFast_sound ch2B_pe_chk_87 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_88 (by omega) (by omega))) else (if h : i < 9439 then (if h : i < 9364 then checkRangeFast_sound ch2B_pe_chk_89 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_90 (by omega) (by omega)) else (if h : i < 9526 then checkRangeFast_sound ch2B_pe_chk_91 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_92 (by omega) (by omega))))
                else
                  if h : i < 9980 then
                    (if h : i < 9809 then (if h : i < 9740 then checkRangeFast_sound ch2B_pe_chk_93 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_94 (by omega) (by omega)) else (if h : i < 9893 then checkRangeFast_sound ch2B_pe_chk_95 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_96 (by omega) (by omega)))
                  else
                    (if h : i < 10163 then (if h : i < 10068 then checkRangeFast_sound ch2B_pe_chk_97 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_98 (by omega) (by omega)) else (if h : i < 10234 then checkRangeFast_sound ch2B_pe_chk_99 (by omega) (by omega) else (if h : i < 10315 then checkRangeFast_sound ch2B_pe_chk_100 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_101 (by omega) (by omega))))
            else
              if h : i < 11926 then
                if h : i < 11095 then
                  (if h : i < 10742 then (if h : i < 10563 then (if h : i < 10473 then checkRangeFast_sound ch2B_pe_chk_102 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_103 (by omega) (by omega)) else (if h : i < 10651 then checkRangeFast_sound ch2B_pe_chk_104 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_105 (by omega) (by omega))) else (if h : i < 10906 then (if h : i < 10824 then checkRangeFast_sound ch2B_pe_chk_106 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_107 (by omega) (by omega)) else (if h : i < 10993 then checkRangeFast_sound ch2B_pe_chk_108 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_109 (by omega) (by omega))))
                else
                  if h : i < 11450 then
                    (if h : i < 11268 then (if h : i < 11157 then checkRangeFast_sound ch2B_pe_chk_110 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_111 (by omega) (by omega)) else (if h : i < 11374 then checkRangeFast_sound ch2B_pe_chk_112 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_113 (by omega) (by omega)))
                  else
                    (if h : i < 11639 then (if h : i < 11543 then checkRangeFast_sound ch2B_pe_chk_114 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_115 (by omega) (by omega)) else (if h : i < 11711 then checkRangeFast_sound ch2B_pe_chk_116 (by omega) (by omega) else (if h : i < 11845 then checkRangeFast_sound ch2B_pe_chk_117 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_118 (by omega) (by omega))))
              else
                if h : i < 12908 then
                  (if h : i < 12411 then (if h : i < 12127 then (if h : i < 12031 then checkRangeFast_sound ch2B_pe_chk_119 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_120 (by omega) (by omega)) else (if h : i < 12232 then checkRangeFast_sound ch2B_pe_chk_121 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_122 (by omega) (by omega))) else (if h : i < 12633 then (if h : i < 12525 then checkRangeFast_sound ch2B_pe_chk_123 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_124 (by omega) (by omega)) else (if h : i < 12760 then checkRangeFast_sound ch2B_pe_chk_125 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_126 (by omega) (by omega))))
                else
                  if h : i < 13384 then
                    (if h : i < 13135 then (if h : i < 13013 then checkRangeFast_sound ch2B_pe_chk_127 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_128 (by omega) (by omega)) else (if h : i < 13259 then checkRangeFast_sound ch2B_pe_chk_129 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_130 (by omega) (by omega)))
                  else
                    (if h : i < 13627 then (if h : i < 13492 then checkRangeFast_sound ch2B_pe_chk_131 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_132 (by omega) (by omega)) else (if h : i < 13702 then checkRangeFast_sound ch2B_pe_chk_133 (by omega) (by omega) else (if h : i < 13796 then checkRangeFast_sound ch2B_pe_chk_134 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_135 (by omega) (by omega))))
        else
          if h : i < 20146 then
            if h : i < 17004 then
              if h : i < 15538 then
                if h : i < 14673 then
                  (if h : i < 14297 then (if h : i < 14124 then (if h : i < 14044 then checkRangeFast_sound ch2B_pe_chk_136 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_137 (by omega) (by omega)) else (if h : i < 14199 then checkRangeFast_sound ch2B_pe_chk_138 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_139 (by omega) (by omega))) else (if h : i < 14535 then (if h : i < 14445 then checkRangeFast_sound ch2B_pe_chk_140 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_141 (by omega) (by omega)) else (if h : i < 14605 then checkRangeFast_sound ch2B_pe_chk_142 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_143 (by omega) (by omega))))
                else
                  if h : i < 15070 then
                    (if h : i < 14933 then (if h : i < 14784 then checkRangeFast_sound ch2B_pe_chk_144 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_145 (by omega) (by omega)) else (if h : i < 14997 then checkRangeFast_sound ch2B_pe_chk_146 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_147 (by omega) (by omega)))
                  else
                    (if h : i < 15224 then (if h : i < 15134 then checkRangeFast_sound ch2B_pe_chk_148 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_149 (by omega) (by omega)) else (if h : i < 15354 then checkRangeFast_sound ch2B_pe_chk_150 (by omega) (by omega) else (if h : i < 15471 then checkRangeFast_sound ch2B_pe_chk_151 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_152 (by omega) (by omega))))
              else
                if h : i < 16212 then
                  (if h : i < 15867 then (if h : i < 15677 then (if h : i < 15605 then checkRangeFast_sound ch2B_pe_chk_153 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_154 (by omega) (by omega)) else (if h : i < 15761 then checkRangeFast_sound ch2B_pe_chk_155 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_156 (by omega) (by omega))) else (if h : i < 16070 then (if h : i < 16008 then checkRangeFast_sound ch2B_pe_chk_157 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_158 (by omega) (by omega)) else (if h : i < 16135 then checkRangeFast_sound ch2B_pe_chk_159 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_160 (by omega) (by omega))))
                else
                  if h : i < 16639 then
                    (if h : i < 16385 then (if h : i < 16297 then checkRangeFast_sound ch2B_pe_chk_161 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_162 (by omega) (by omega)) else (if h : i < 16492 then checkRangeFast_sound ch2B_pe_chk_163 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_164 (by omega) (by omega)))
                  else
                    (if h : i < 16770 then (if h : i < 16711 then checkRangeFast_sound ch2B_pe_chk_165 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_166 (by omega) (by omega)) else (if h : i < 16851 then checkRangeFast_sound ch2B_pe_chk_167 (by omega) (by omega) else (if h : i < 16927 then checkRangeFast_sound ch2B_pe_chk_168 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_169 (by omega) (by omega))))
            else
              if h : i < 18566 then
                if h : i < 17719 then
                  (if h : i < 17374 then (if h : i < 17243 then (if h : i < 17136 then checkRangeFast_sound ch2B_pe_chk_170 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_171 (by omega) (by omega)) else (if h : i < 17306 then checkRangeFast_sound ch2B_pe_chk_172 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_173 (by omega) (by omega))) else (if h : i < 17540 then (if h : i < 17458 then checkRangeFast_sound ch2B_pe_chk_174 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_175 (by omega) (by omega)) else (if h : i < 17616 then checkRangeFast_sound ch2B_pe_chk_176 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_177 (by omega) (by omega))))
                else
                  if h : i < 18089 then
                    (if h : i < 17928 then (if h : i < 17843 then checkRangeFast_sound ch2B_pe_chk_178 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_179 (by omega) (by omega)) else (if h : i < 17999 then checkRangeFast_sound ch2B_pe_chk_180 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_181 (by omega) (by omega)))
                  else
                    (if h : i < 18238 then (if h : i < 18171 then checkRangeFast_sound ch2B_pe_chk_182 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_183 (by omega) (by omega)) else (if h : i < 18318 then checkRangeFast_sound ch2B_pe_chk_184 (by omega) (by omega) else (if h : i < 18451 then checkRangeFast_sound ch2B_pe_chk_185 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_186 (by omega) (by omega))))
              else
                if h : i < 19325 then
                  (if h : i < 18894 then (if h : i < 18742 then (if h : i < 18642 then checkRangeFast_sound ch2B_pe_chk_187 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_188 (by omega) (by omega)) else (if h : i < 18822 then checkRangeFast_sound ch2B_pe_chk_189 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_190 (by omega) (by omega))) else (if h : i < 19107 then (if h : i < 18979 then checkRangeFast_sound ch2B_pe_chk_191 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_192 (by omega) (by omega)) else (if h : i < 19233 then checkRangeFast_sound ch2B_pe_chk_193 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_194 (by omega) (by omega))))
                else
                  if h : i < 19656 then
                    (if h : i < 19483 then (if h : i < 19413 then checkRangeFast_sound ch2B_pe_chk_195 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_196 (by omega) (by omega)) else (if h : i < 19558 then checkRangeFast_sound ch2B_pe_chk_197 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_198 (by omega) (by omega)))
                  else
                    (if h : i < 19897 then (if h : i < 19772 then checkRangeFast_sound ch2B_pe_chk_199 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_200 (by omega) (by omega)) else (if h : i < 19994 then checkRangeFast_sound ch2B_pe_chk_201 (by omega) (by omega) else (if h : i < 20070 then checkRangeFast_sound ch2B_pe_chk_202 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_203 (by omega) (by omega))))
          else
            if h : i < 23070 then
              if h : i < 21637 then
                if h : i < 20856 then
                  (if h : i < 20539 then (if h : i < 20321 then (if h : i < 20230 then checkRangeFast_sound ch2B_pe_chk_204 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_205 (by omega) (by omega)) else (if h : i < 20455 then checkRangeFast_sound ch2B_pe_chk_206 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_207 (by omega) (by omega))) else (if h : i < 20706 then (if h : i < 20624 then checkRangeFast_sound ch2B_pe_chk_208 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_209 (by omega) (by omega)) else (if h : i < 20772 then checkRangeFast_sound ch2B_pe_chk_210 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_211 (by omega) (by omega))))
                else
                  if h : i < 21222 then
                    (if h : i < 21081 then (if h : i < 20982 then checkRangeFast_sound ch2B_pe_chk_212 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_213 (by omega) (by omega)) else (if h : i < 21161 then checkRangeFast_sound ch2B_pe_chk_214 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_215 (by omega) (by omega)))
                  else
                    (if h : i < 21395 then (if h : i < 21290 then checkRangeFast_sound ch2B_pe_chk_216 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_217 (by omega) (by omega)) else (if h : i < 21492 then checkRangeFast_sound ch2B_pe_chk_218 (by omega) (by omega) else (if h : i < 21579 then checkRangeFast_sound ch2B_pe_chk_219 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_220 (by omega) (by omega))))
              else
                if h : i < 22301 then
                  (if h : i < 21968 then (if h : i < 21782 then (if h : i < 21706 then checkRangeFast_sound ch2B_pe_chk_221 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_222 (by omega) (by omega)) else (if h : i < 21882 then checkRangeFast_sound ch2B_pe_chk_223 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_224 (by omega) (by omega))) else (if h : i < 22090 then (if h : i < 22030 then checkRangeFast_sound ch2B_pe_chk_225 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_226 (by omega) (by omega)) else (if h : i < 22201 then checkRangeFast_sound ch2B_pe_chk_227 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_228 (by omega) (by omega))))
                else
                  if h : i < 22632 then
                    (if h : i < 22427 then (if h : i < 22361 then checkRangeFast_sound ch2B_pe_chk_229 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_230 (by omega) (by omega)) else (if h : i < 22544 then checkRangeFast_sound ch2B_pe_chk_231 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_232 (by omega) (by omega)))
                  else
                    (if h : i < 22818 then (if h : i < 22699 then checkRangeFast_sound ch2B_pe_chk_233 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_234 (by omega) (by omega)) else (if h : i < 22895 then checkRangeFast_sound ch2B_pe_chk_235 (by omega) (by omega) else (if h : i < 22968 then checkRangeFast_sound ch2B_pe_chk_236 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_237 (by omega) (by omega))))
            else
              if h : i < 25112 then
                if h : i < 24079 then
                  (if h : i < 23417 then (if h : i < 23230 then (if h : i < 23137 then checkRangeFast_sound ch2B_pe_chk_238 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_239 (by omega) (by omega)) else (if h : i < 23314 then checkRangeFast_sound ch2B_pe_chk_240 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_241 (by omega) (by omega))) else (if h : i < 23766 then (if h : i < 23538 then checkRangeFast_sound ch2B_pe_chk_242 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_243 (by omega) (by omega)) else (if h : i < 23924 then checkRangeFast_sound ch2B_pe_chk_244 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_245 (by omega) (by omega))))
                else
                  if h : i < 24560 then
                    (if h : i < 24320 then (if h : i < 24228 then checkRangeFast_sound ch2B_pe_chk_246 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_247 (by omega) (by omega)) else (if h : i < 24481 then checkRangeFast_sound ch2B_pe_chk_248 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_249 (by omega) (by omega)))
                  else
                    (if h : i < 24787 then (if h : i < 24688 then checkRangeFast_sound ch2B_pe_chk_250 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_251 (by omega) (by omega)) else (if h : i < 24876 then checkRangeFast_sound ch2B_pe_chk_252 (by omega) (by omega) else (if h : i < 24975 then checkRangeFast_sound ch2B_pe_chk_253 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_254 (by omega) (by omega))))
              else
                if h : i < 25993 then
                  if h : i < 25519 then
                    (if h : i < 25266 then (if h : i < 25185 then checkRangeFast_sound ch2B_pe_chk_255 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_256 (by omega) (by omega)) else (if h : i < 25380 then checkRangeFast_sound ch2B_pe_chk_257 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_258 (by omega) (by omega)))
                  else
                    (if h : i < 25666 then (if h : i < 25594 then checkRangeFast_sound ch2B_pe_chk_259 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_260 (by omega) (by omega)) else (if h : i < 25756 then checkRangeFast_sound ch2B_pe_chk_261 (by omega) (by omega) else (if h : i < 25879 then checkRangeFast_sound ch2B_pe_chk_262 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_263 (by omega) (by omega))))
                else
                  if h : i < 26322 then
                    (if h : i < 26146 then (if h : i < 26073 then checkRangeFast_sound ch2B_pe_chk_264 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_265 (by omega) (by omega)) else (if h : i < 26228 then checkRangeFast_sound ch2B_pe_chk_266 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_267 (by omega) (by omega)))
                  else
                    (if h : i < 26530 then (if h : i < 26451 then checkRangeFast_sound ch2B_pe_chk_268 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_269 (by omega) (by omega)) else (if h : i < 26607 then checkRangeFast_sound ch2B_pe_chk_270 (by omega) (by omega) else (if h : i < 26687 then checkRangeFast_sound ch2B_pe_chk_271 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_272 (by omega) (by omega))))
      else
        if h : i < 39405 then
          if h : i < 32363 then
            if h : i < 29611 then
              if h : i < 28246 then
                if h : i < 27473 then
                  (if h : i < 27146 then (if h : i < 26985 then (if h : i < 26874 then checkRangeFast_sound ch2B_pe_chk_273 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_274 (by omega) (by omega)) else (if h : i < 27068 then checkRangeFast_sound ch2B_pe_chk_275 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_276 (by omega) (by omega))) else (if h : i < 27281 then (if h : i < 27216 then checkRangeFast_sound ch2B_pe_chk_277 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_278 (by omega) (by omega)) else (if h : i < 27355 then checkRangeFast_sound ch2B_pe_chk_279 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_280 (by omega) (by omega))))
                else
                  if h : i < 27791 then
                    (if h : i < 27646 then (if h : i < 27566 then checkRangeFast_sound ch2B_pe_chk_281 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_282 (by omega) (by omega)) else (if h : i < 27722 then checkRangeFast_sound ch2B_pe_chk_283 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_284 (by omega) (by omega)))
                  else
                    (if h : i < 27922 then (if h : i < 27855 then checkRangeFast_sound ch2B_pe_chk_285 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_286 (by omega) (by omega)) else (if h : i < 28017 then checkRangeFast_sound ch2B_pe_chk_287 (by omega) (by omega) else (if h : i < 28144 then checkRangeFast_sound ch2B_pe_chk_288 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_289 (by omega) (by omega))))
              else
                if h : i < 28884 then
                  (if h : i < 28506 then (if h : i < 28386 then (if h : i < 28326 then checkRangeFast_sound ch2B_pe_chk_290 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_291 (by omega) (by omega)) else (if h : i < 28451 then checkRangeFast_sound ch2B_pe_chk_292 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_293 (by omega) (by omega))) else (if h : i < 28663 then (if h : i < 28573 then checkRangeFast_sound ch2B_pe_chk_294 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_295 (by omega) (by omega)) else (if h : i < 28778 then checkRangeFast_sound ch2B_pe_chk_296 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_297 (by omega) (by omega))))
                else
                  if h : i < 29160 then
                    (if h : i < 29026 then (if h : i < 28962 then checkRangeFast_sound ch2B_pe_chk_298 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_299 (by omega) (by omega)) else (if h : i < 29097 then checkRangeFast_sound ch2B_pe_chk_300 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_301 (by omega) (by omega)))
                  else
                    (if h : i < 29309 then (if h : i < 29222 then checkRangeFast_sound ch2B_pe_chk_302 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_303 (by omega) (by omega)) else (if h : i < 29399 then checkRangeFast_sound ch2B_pe_chk_304 (by omega) (by omega) else (if h : i < 29530 then checkRangeFast_sound ch2B_pe_chk_305 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_306 (by omega) (by omega))))
            else
              if h : i < 31030 then
                if h : i < 30252 then
                  (if h : i < 29886 then (if h : i < 29754 then (if h : i < 29681 then checkRangeFast_sound ch2B_pe_chk_307 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_308 (by omega) (by omega)) else (if h : i < 29822 then checkRangeFast_sound ch2B_pe_chk_309 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_310 (by omega) (by omega))) else (if h : i < 30023 then (if h : i < 29963 then checkRangeFast_sound ch2B_pe_chk_311 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_312 (by omega) (by omega)) else (if h : i < 30123 then checkRangeFast_sound ch2B_pe_chk_313 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_314 (by omega) (by omega))))
                else
                  if h : i < 30543 then
                    (if h : i < 30408 then (if h : i < 30326 then checkRangeFast_sound ch2B_pe_chk_315 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_316 (by omega) (by omega)) else (if h : i < 30473 then checkRangeFast_sound ch2B_pe_chk_317 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_318 (by omega) (by omega)))
                  else
                    (if h : i < 30668 then (if h : i < 30608 then checkRangeFast_sound ch2B_pe_chk_319 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_320 (by omega) (by omega)) else (if h : i < 30801 then checkRangeFast_sound ch2B_pe_chk_321 (by omega) (by omega) else (if h : i < 30938 then checkRangeFast_sound ch2B_pe_chk_322 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_323 (by omega) (by omega))))
              else
                if h : i < 31688 then
                  (if h : i < 31286 then (if h : i < 31164 then (if h : i < 31100 then checkRangeFast_sound ch2B_pe_chk_324 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_325 (by omega) (by omega)) else (if h : i < 31229 then checkRangeFast_sound ch2B_pe_chk_326 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_327 (by omega) (by omega))) else (if h : i < 31533 then (if h : i < 31373 then checkRangeFast_sound ch2B_pe_chk_328 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_329 (by omega) (by omega)) else (if h : i < 31610 then checkRangeFast_sound ch2B_pe_chk_330 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_331 (by omega) (by omega))))
                else
                  if h : i < 32033 then
                    (if h : i < 31814 then (if h : i < 31757 then checkRangeFast_sound ch2B_pe_chk_332 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_333 (by omega) (by omega)) else (if h : i < 31890 then checkRangeFast_sound ch2B_pe_chk_334 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_335 (by omega) (by omega)))
                  else
                    (if h : i < 32189 then (if h : i < 32121 then checkRangeFast_sound ch2B_pe_chk_336 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_337 (by omega) (by omega)) else (if h : i < 32245 then checkRangeFast_sound ch2B_pe_chk_338 (by omega) (by omega) else (if h : i < 32300 then checkRangeFast_sound ch2B_pe_chk_339 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_340 (by omega) (by omega))))
          else
            if h : i < 35147 then
              if h : i < 33668 then
                if h : i < 33011 then
                  (if h : i < 32709 then (if h : i < 32558 then (if h : i < 32434 then checkRangeFast_sound ch2B_pe_chk_341 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_342 (by omega) (by omega)) else (if h : i < 32635 then checkRangeFast_sound ch2B_pe_chk_343 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_344 (by omega) (by omega))) else (if h : i < 32836 then (if h : i < 32767 then checkRangeFast_sound ch2B_pe_chk_345 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_346 (by omega) (by omega)) else (if h : i < 32916 then checkRangeFast_sound ch2B_pe_chk_347 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_348 (by omega) (by omega))))
                else
                  if h : i < 33282 then
                    (if h : i < 33148 then (if h : i < 33088 then checkRangeFast_sound ch2B_pe_chk_349 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_350 (by omega) (by omega)) else (if h : i < 33220 then checkRangeFast_sound ch2B_pe_chk_351 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_352 (by omega) (by omega)))
                  else
                    (if h : i < 33448 then (if h : i < 33358 then checkRangeFast_sound ch2B_pe_chk_353 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_354 (by omega) (by omega)) else (if h : i < 33519 then checkRangeFast_sound ch2B_pe_chk_355 (by omega) (by omega) else (if h : i < 33599 then checkRangeFast_sound ch2B_pe_chk_356 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_357 (by omega) (by omega))))
              else
                if h : i < 34330 then
                  (if h : i < 33988 then (if h : i < 33840 then (if h : i < 33744 then checkRangeFast_sound ch2B_pe_chk_358 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_359 (by omega) (by omega)) else (if h : i < 33908 then checkRangeFast_sound ch2B_pe_chk_360 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_361 (by omega) (by omega))) else (if h : i < 34157 then (if h : i < 34061 then checkRangeFast_sound ch2B_pe_chk_362 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_363 (by omega) (by omega)) else (if h : i < 34253 then checkRangeFast_sound ch2B_pe_chk_364 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_365 (by omega) (by omega))))
                else
                  if h : i < 34671 then
                    (if h : i < 34498 then (if h : i < 34421 then checkRangeFast_sound ch2B_pe_chk_366 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_367 (by omega) (by omega)) else (if h : i < 34568 then checkRangeFast_sound ch2B_pe_chk_368 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_369 (by omega) (by omega)))
                  else
                    (if h : i < 34842 then (if h : i < 34750 then checkRangeFast_sound ch2B_pe_chk_370 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_371 (by omega) (by omega)) else (if h : i < 34934 then checkRangeFast_sound ch2B_pe_chk_372 (by omega) (by omega) else (if h : i < 35028 then checkRangeFast_sound ch2B_pe_chk_373 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_374 (by omega) (by omega))))
            else
              if h : i < 37519 then
                if h : i < 36468 then
                  (if h : i < 35890 then (if h : i < 35569 then (if h : i < 35362 then checkRangeFast_sound ch2B_pe_chk_375 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_376 (by omega) (by omega)) else (if h : i < 35711 then checkRangeFast_sound ch2B_pe_chk_377 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_378 (by omega) (by omega))) else (if h : i < 36194 then (if h : i < 36014 then checkRangeFast_sound ch2B_pe_chk_379 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_380 (by omega) (by omega)) else (if h : i < 36300 then checkRangeFast_sound ch2B_pe_chk_381 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_382 (by omega) (by omega))))
                else
                  if h : i < 36947 then
                    (if h : i < 36685 then (if h : i < 36567 then checkRangeFast_sound ch2B_pe_chk_383 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_384 (by omega) (by omega)) else (if h : i < 36846 then checkRangeFast_sound ch2B_pe_chk_385 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_386 (by omega) (by omega)))
                  else
                    (if h : i < 37168 then (if h : i < 37049 then checkRangeFast_sound ch2B_pe_chk_387 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_388 (by omega) (by omega)) else (if h : i < 37322 then checkRangeFast_sound ch2B_pe_chk_389 (by omega) (by omega) else (if h : i < 37418 then checkRangeFast_sound ch2B_pe_chk_390 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_391 (by omega) (by omega))))
              else
                if h : i < 38457 then
                  (if h : i < 37989 then (if h : i < 37806 then (if h : i < 37629 then checkRangeFast_sound ch2B_pe_chk_392 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_393 (by omega) (by omega)) else (if h : i < 37890 then checkRangeFast_sound ch2B_pe_chk_394 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_395 (by omega) (by omega))) else (if h : i < 38209 then (if h : i < 38084 then checkRangeFast_sound ch2B_pe_chk_396 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_397 (by omega) (by omega)) else (if h : i < 38360 then checkRangeFast_sound ch2B_pe_chk_398 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_399 (by omega) (by omega))))
                else
                  if h : i < 38898 then
                    (if h : i < 38636 then (if h : i < 38552 then checkRangeFast_sound ch2B_pe_chk_400 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_401 (by omega) (by omega)) else (if h : i < 38745 then checkRangeFast_sound ch2B_pe_chk_402 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_403 (by omega) (by omega)))
                  else
                    (if h : i < 39110 then (if h : i < 39014 then checkRangeFast_sound ch2B_pe_chk_404 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_405 (by omega) (by omega)) else (if h : i < 39200 then checkRangeFast_sound ch2B_pe_chk_406 (by omega) (by omega) else (if h : i < 39289 then checkRangeFast_sound ch2B_pe_chk_407 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_408 (by omega) (by omega))))
        else
          if h : i < 45484 then
            if h : i < 42689 then
              if h : i < 41153 then
                if h : i < 40271 then
                  (if h : i < 39824 then (if h : i < 39637 then (if h : i < 39541 then checkRangeFast_sound ch2B_pe_chk_409 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_410 (by omega) (by omega)) else (if h : i < 39730 then checkRangeFast_sound ch2B_pe_chk_411 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_412 (by omega) (by omega))) else (if h : i < 40016 then (if h : i < 39919 then checkRangeFast_sound ch2B_pe_chk_413 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_414 (by omega) (by omega)) else (if h : i < 40166 then checkRangeFast_sound ch2B_pe_chk_415 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_416 (by omega) (by omega))))
                else
                  if h : i < 40630 then
                    (if h : i < 40448 then (if h : i < 40355 then checkRangeFast_sound ch2B_pe_chk_417 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_418 (by omega) (by omega)) else (if h : i < 40541 then checkRangeFast_sound ch2B_pe_chk_419 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_420 (by omega) (by omega)))
                  else
                    (if h : i < 40877 then (if h : i < 40722 then checkRangeFast_sound ch2B_pe_chk_421 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_422 (by omega) (by omega)) else (if h : i < 40974 then checkRangeFast_sound ch2B_pe_chk_423 (by omega) (by omega) else (if h : i < 41074 then checkRangeFast_sound ch2B_pe_chk_424 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_425 (by omega) (by omega))))
              else
                if h : i < 41872 then
                  (if h : i < 41597 then (if h : i < 41298 then (if h : i < 41216 then checkRangeFast_sound ch2B_pe_chk_426 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_427 (by omega) (by omega)) else (if h : i < 41480 then checkRangeFast_sound ch2B_pe_chk_428 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_429 (by omega) (by omega))) else (if h : i < 41748 then (if h : i < 41684 then checkRangeFast_sound ch2B_pe_chk_430 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_431 (by omega) (by omega)) else (if h : i < 41799 then checkRangeFast_sound ch2B_pe_chk_432 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_433 (by omega) (by omega))))
                else
                  if h : i < 42267 then
                    (if h : i < 42144 then (if h : i < 42049 then checkRangeFast_sound ch2B_pe_chk_434 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_435 (by omega) (by omega)) else (if h : i < 42215 then checkRangeFast_sound ch2B_pe_chk_436 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_437 (by omega) (by omega)))
                  else
                    (if h : i < 42414 then (if h : i < 42332 then checkRangeFast_sound ch2B_pe_chk_438 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_439 (by omega) (by omega)) else (if h : i < 42539 then checkRangeFast_sound ch2B_pe_chk_440 (by omega) (by omega) else (if h : i < 42629 then checkRangeFast_sound ch2B_pe_chk_441 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_442 (by omega) (by omega))))
            else
              if h : i < 43943 then
                if h : i < 43254 then
                  (if h : i < 42999 then (if h : i < 42792 then (if h : i < 42740 then checkRangeFast_sound ch2B_pe_chk_443 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_444 (by omega) (by omega)) else (if h : i < 42872 then checkRangeFast_sound ch2B_pe_chk_445 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_446 (by omega) (by omega))) else (if h : i < 43130 then (if h : i < 43072 then checkRangeFast_sound ch2B_pe_chk_447 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_448 (by omega) (by omega)) else (if h : i < 43186 then checkRangeFast_sound ch2B_pe_chk_449 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_450 (by omega) (by omega))))
                else
                  if h : i < 43573 then
                    (if h : i < 43454 then (if h : i < 43370 then checkRangeFast_sound ch2B_pe_chk_451 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_452 (by omega) (by omega)) else (if h : i < 43511 then checkRangeFast_sound ch2B_pe_chk_453 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_454 (by omega) (by omega)))
                  else
                    (if h : i < 43701 then (if h : i < 43627 then checkRangeFast_sound ch2B_pe_chk_455 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_456 (by omega) (by omega)) else (if h : i < 43804 then checkRangeFast_sound ch2B_pe_chk_457 (by omega) (by omega) else (if h : i < 43877 then checkRangeFast_sound ch2B_pe_chk_458 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_459 (by omega) (by omega))))
              else
                if h : i < 44614 then
                  (if h : i < 44257 then (if h : i < 44080 then (if h : i < 44002 then checkRangeFast_sound ch2B_pe_chk_460 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_461 (by omega) (by omega)) else (if h : i < 44188 then checkRangeFast_sound ch2B_pe_chk_462 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_463 (by omega) (by omega))) else (if h : i < 44398 then (if h : i < 44327 then checkRangeFast_sound ch2B_pe_chk_464 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_465 (by omega) (by omega)) else (if h : i < 44526 then checkRangeFast_sound ch2B_pe_chk_466 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_467 (by omega) (by omega))))
                else
                  if h : i < 44995 then
                    (if h : i < 44793 then (if h : i < 44687 then checkRangeFast_sound ch2B_pe_chk_468 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_469 (by omega) (by omega)) else (if h : i < 44874 then checkRangeFast_sound ch2B_pe_chk_470 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_471 (by omega) (by omega)))
                  else
                    (if h : i < 45171 then (if h : i < 45075 then checkRangeFast_sound ch2B_pe_chk_472 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_473 (by omega) (by omega)) else (if h : i < 45276 then checkRangeFast_sound ch2B_pe_chk_474 (by omega) (by omega) else (if h : i < 45369 then checkRangeFast_sound ch2B_pe_chk_475 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_476 (by omega) (by omega))))
          else
            if h : i < 48538 then
              if h : i < 47252 then
                if h : i < 46477 then
                  (if h : i < 46046 then (if h : i < 45780 then (if h : i < 45667 then checkRangeFast_sound ch2B_pe_chk_477 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_478 (by omega) (by omega)) else (if h : i < 45899 then checkRangeFast_sound ch2B_pe_chk_479 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_480 (by omega) (by omega))) else (if h : i < 46259 then (if h : i < 46136 then checkRangeFast_sound ch2B_pe_chk_481 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_482 (by omega) (by omega)) else (if h : i < 46335 then checkRangeFast_sound ch2B_pe_chk_483 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_484 (by omega) (by omega))))
                else
                  if h : i < 46847 then
                    (if h : i < 46613 then (if h : i < 46535 then checkRangeFast_sound ch2B_pe_chk_485 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_486 (by omega) (by omega)) else (if h : i < 46739 then checkRangeFast_sound ch2B_pe_chk_487 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_488 (by omega) (by omega)))
                  else
                    (if h : i < 46967 then (if h : i < 46895 then checkRangeFast_sound ch2B_pe_chk_489 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_490 (by omega) (by omega)) else (if h : i < 47060 then checkRangeFast_sound ch2B_pe_chk_491 (by omega) (by omega) else (if h : i < 47198 then checkRangeFast_sound ch2B_pe_chk_492 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_493 (by omega) (by omega))))
              else
                if h : i < 47830 then
                  (if h : i < 47591 then (if h : i < 47386 then (if h : i < 47319 then checkRangeFast_sound ch2B_pe_chk_494 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_495 (by omega) (by omega)) else (if h : i < 47471 then checkRangeFast_sound ch2B_pe_chk_496 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_497 (by omega) (by omega))) else (if h : i < 47709 then (if h : i < 47643 then checkRangeFast_sound ch2B_pe_chk_498 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_499 (by omega) (by omega)) else (if h : i < 47773 then checkRangeFast_sound ch2B_pe_chk_500 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_501 (by omega) (by omega))))
                else
                  if h : i < 48160 then
                    (if h : i < 48057 then (if h : i < 47916 then checkRangeFast_sound ch2B_pe_chk_502 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_503 (by omega) (by omega)) else (if h : i < 48094 then checkRangeFast_sound ch2B_pe_chk_504 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_505 (by omega) (by omega)))
                  else
                    (if h : i < 48274 then (if h : i < 48222 then checkRangeFast_sound ch2B_pe_chk_506 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_507 (by omega) (by omega)) else (if h : i < 48335 then checkRangeFast_sound ch2B_pe_chk_508 (by omega) (by omega) else (if h : i < 48443 then checkRangeFast_sound ch2B_pe_chk_509 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_510 (by omega) (by omega))))
            else
              if h : i < 49673 then
                if h : i < 49078 then
                  (if h : i < 48753 then (if h : i < 48642 then (if h : i < 48573 then checkRangeFast_sound ch2B_pe_chk_511 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_512 (by omega) (by omega)) else (if h : i < 48698 then checkRangeFast_sound ch2B_pe_chk_513 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_514 (by omega) (by omega))) else (if h : i < 48898 then (if h : i < 48817 then checkRangeFast_sound ch2B_pe_chk_515 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_516 (by omega) (by omega)) else (if h : i < 49006 then checkRangeFast_sound ch2B_pe_chk_517 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_518 (by omega) (by omega))))
                else
                  if h : i < 49304 then
                    (if h : i < 49206 then (if h : i < 49143 then checkRangeFast_sound ch2B_pe_chk_519 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_520 (by omega) (by omega)) else (if h : i < 49252 then checkRangeFast_sound ch2B_pe_chk_521 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_522 (by omega) (by omega)))
                  else
                    (if h : i < 49432 then (if h : i < 49361 then checkRangeFast_sound ch2B_pe_chk_523 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_524 (by omega) (by omega)) else (if h : i < 49527 then checkRangeFast_sound ch2B_pe_chk_525 (by omega) (by omega) else (if h : i < 49626 then checkRangeFast_sound ch2B_pe_chk_526 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_527 (by omega) (by omega))))
              else
                if h : i < 50327 then
                  if h : i < 49911 then
                    (if h : i < 49802 then (if h : i < 49746 then checkRangeFast_sound ch2B_pe_chk_528 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_529 (by omega) (by omega)) else (if h : i < 49854 then checkRangeFast_sound ch2B_pe_chk_530 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_531 (by omega) (by omega)))
                  else
                    (if h : i < 50036 then (if h : i < 49969 then checkRangeFast_sound ch2B_pe_chk_532 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_533 (by omega) (by omega)) else (if h : i < 50120 then checkRangeFast_sound ch2B_pe_chk_534 (by omega) (by omega) else (if h : i < 50223 then checkRangeFast_sound ch2B_pe_chk_535 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_536 (by omega) (by omega))))
                else
                  if h : i < 50537 then
                    (if h : i < 50435 then (if h : i < 50377 then checkRangeFast_sound ch2B_pe_chk_537 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_538 (by omega) (by omega)) else (if h : i < 50479 then checkRangeFast_sound ch2B_pe_chk_539 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_540 (by omega) (by omega)))
                  else
                    (if h : i < 50650 then (if h : i < 50594 then checkRangeFast_sound ch2B_pe_chk_541 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_542 (by omega) (by omega)) else (if h : i < 50703 then checkRangeFast_sound ch2B_pe_chk_543 (by omega) (by omega) else (if h : i < 50786 then checkRangeFast_sound ch2B_pe_chk_544 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_545 (by omega) (by omega))))

private theorem ch2B_pe_all_1 : ∀ i, 50880 ≤ i → i < 91306 → (checkPEdgeByVStepAt ch2B_Mv ch2B_pools ch2B_vStep ch2B_peByP1) i = true := fun i hlo hi =>
      if h : i < 72406 then
        if h : i < 61333 then
          if h : i < 55365 then
            if h : i < 53207 then
              if h : i < 51973 then
                if h : i < 51356 then
                  (if h : i < 51132 then (if h : i < 51019 then (if h : i < 50962 then checkRangeFast_sound ch2B_pe_chk_546 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_547 (by omega) (by omega)) else (if h : i < 51066 then checkRangeFast_sound ch2B_pe_chk_548 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_549 (by omega) (by omega))) else (if h : i < 51247 then (if h : i < 51187 then checkRangeFast_sound ch2B_pe_chk_550 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_551 (by omega) (by omega)) else (if h : i < 51292 then checkRangeFast_sound ch2B_pe_chk_552 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_553 (by omega) (by omega))))
                else
                  if h : i < 51690 then
                    (if h : i < 51570 then (if h : i < 51451 then checkRangeFast_sound ch2B_pe_chk_554 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_555 (by omega) (by omega)) else (if h : i < 51633 then checkRangeFast_sound ch2B_pe_chk_556 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_557 (by omega) (by omega)))
                  else
                    (if h : i < 51824 then (if h : i < 51764 then checkRangeFast_sound ch2B_pe_chk_558 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_559 (by omega) (by omega)) else (if h : i < 51877 then checkRangeFast_sound ch2B_pe_chk_560 (by omega) (by omega) else (if h : i < 51920 then checkRangeFast_sound ch2B_pe_chk_561 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_562 (by omega) (by omega))))
              else
                if h : i < 52569 then
                  (if h : i < 52312 then (if h : i < 52146 then (if h : i < 52025 then checkRangeFast_sound ch2B_pe_chk_563 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_564 (by omega) (by omega)) else (if h : i < 52248 then checkRangeFast_sound ch2B_pe_chk_565 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_566 (by omega) (by omega))) else (if h : i < 52469 then (if h : i < 52402 then checkRangeFast_sound ch2B_pe_chk_567 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_568 (by omega) (by omega)) else (if h : i < 52520 then checkRangeFast_sound ch2B_pe_chk_569 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_570 (by omega) (by omega))))
                else
                  if h : i < 52943 then
                    (if h : i < 52713 then (if h : i < 52616 then checkRangeFast_sound ch2B_pe_chk_571 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_572 (by omega) (by omega)) else (if h : i < 52851 then checkRangeFast_sound ch2B_pe_chk_573 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_574 (by omega) (by omega)))
                  else
                    (if h : i < 53070 then (if h : i < 53015 then checkRangeFast_sound ch2B_pe_chk_575 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_576 (by omega) (by omega)) else (if h : i < 53120 then checkRangeFast_sound ch2B_pe_chk_577 (by omega) (by omega) else (if h : i < 53171 then checkRangeFast_sound ch2B_pe_chk_578 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_579 (by omega) (by omega))))
            else
              if h : i < 54351 then
                if h : i < 53783 then
                  (if h : i < 53561 then (if h : i < 53370 then (if h : i < 53267 then checkRangeFast_sound ch2B_pe_chk_580 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_581 (by omega) (by omega)) else (if h : i < 53494 then checkRangeFast_sound ch2B_pe_chk_582 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_583 (by omega) (by omega))) else (if h : i < 53667 then (if h : i < 53618 then checkRangeFast_sound ch2B_pe_chk_584 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_585 (by omega) (by omega)) else (if h : i < 53711 then checkRangeFast_sound ch2B_pe_chk_586 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_587 (by omega) (by omega))))
                else
                  if h : i < 54085 then
                    (if h : i < 53966 then (if h : i < 53855 then checkRangeFast_sound ch2B_pe_chk_588 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_589 (by omega) (by omega)) else (if h : i < 54030 then checkRangeFast_sound ch2B_pe_chk_590 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_591 (by omega) (by omega)))
                  else
                    (if h : i < 54174 then (if h : i < 54132 then checkRangeFast_sound ch2B_pe_chk_592 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_593 (by omega) (by omega)) else (if h : i < 54224 then checkRangeFast_sound ch2B_pe_chk_594 (by omega) (by omega) else (if h : i < 54286 then checkRangeFast_sound ch2B_pe_chk_595 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_596 (by omega) (by omega))))
              else
                if h : i < 54858 then
                  (if h : i < 54607 then (if h : i < 54509 then (if h : i < 54451 then checkRangeFast_sound ch2B_pe_chk_597 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_598 (by omega) (by omega)) else (if h : i < 54547 then checkRangeFast_sound ch2B_pe_chk_599 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_600 (by omega) (by omega))) else (if h : i < 54725 then (if h : i < 54666 then checkRangeFast_sound ch2B_pe_chk_601 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_602 (by omega) (by omega)) else (if h : i < 54807 then checkRangeFast_sound ch2B_pe_chk_603 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_604 (by omega) (by omega))))
                else
                  if h : i < 55059 then
                    (if h : i < 54959 then (if h : i < 54903 then checkRangeFast_sound ch2B_pe_chk_605 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_606 (by omega) (by omega)) else (if h : i < 55010 then checkRangeFast_sound ch2B_pe_chk_607 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_608 (by omega) (by omega)))
                  else
                    (if h : i < 55191 then (if h : i < 55131 then checkRangeFast_sound ch2B_pe_chk_609 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_610 (by omega) (by omega)) else (if h : i < 55244 then checkRangeFast_sound ch2B_pe_chk_611 (by omega) (by omega) else (if h : i < 55316 then checkRangeFast_sound ch2B_pe_chk_612 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_613 (by omega) (by omega))))
          else
            if h : i < 58455 then
              if h : i < 56537 then
                if h : i < 55889 then
                  (if h : i < 55623 then (if h : i < 55504 then (if h : i < 55420 then checkRangeFast_sound ch2B_pe_chk_614 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_615 (by omega) (by omega)) else (if h : i < 55569 then checkRangeFast_sound ch2B_pe_chk_616 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_617 (by omega) (by omega))) else (if h : i < 55749 then (if h : i < 55675 then checkRangeFast_sound ch2B_pe_chk_618 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_619 (by omega) (by omega)) else (if h : i < 55828 then checkRangeFast_sound ch2B_pe_chk_620 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_621 (by omega) (by omega))))
                else
                  if h : i < 56159 then
                    (if h : i < 56023 then (if h : i < 55955 then checkRangeFast_sound ch2B_pe_chk_622 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_623 (by omega) (by omega)) else (if h : i < 56078 then checkRangeFast_sound ch2B_pe_chk_624 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_625 (by omega) (by omega)))
                  else
                    (if h : i < 56291 then (if h : i < 56221 then checkRangeFast_sound ch2B_pe_chk_626 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_627 (by omega) (by omega)) else (if h : i < 56359 then checkRangeFast_sound ch2B_pe_chk_628 (by omega) (by omega) else (if h : i < 56445 then checkRangeFast_sound ch2B_pe_chk_629 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_630 (by omega) (by omega))))
              else
                if h : i < 57515 then
                  (if h : i < 57059 then (if h : i < 56782 then (if h : i < 56681 then checkRangeFast_sound ch2B_pe_chk_631 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_632 (by omega) (by omega)) else (if h : i < 56918 then checkRangeFast_sound ch2B_pe_chk_633 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_634 (by omega) (by omega))) else (if h : i < 57280 then (if h : i < 57201 then checkRangeFast_sound ch2B_pe_chk_635 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_636 (by omega) (by omega)) else (if h : i < 57429 then checkRangeFast_sound ch2B_pe_chk_637 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_638 (by omega) (by omega))))
                else
                  if h : i < 57961 then
                    (if h : i < 57743 then (if h : i < 57639 then checkRangeFast_sound ch2B_pe_chk_639 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_640 (by omega) (by omega)) else (if h : i < 57846 then checkRangeFast_sound ch2B_pe_chk_641 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_642 (by omega) (by omega)))
                  else
                    (if h : i < 58149 then (if h : i < 58077 then checkRangeFast_sound ch2B_pe_chk_643 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_644 (by omega) (by omega)) else (if h : i < 58239 then checkRangeFast_sound ch2B_pe_chk_645 (by omega) (by omega) else (if h : i < 58392 then checkRangeFast_sound ch2B_pe_chk_646 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_647 (by omega) (by omega))))
            else
              if h : i < 59913 then
                if h : i < 59155 then
                  (if h : i < 58842 then (if h : i < 58604 then (if h : i < 58530 then checkRangeFast_sound ch2B_pe_chk_648 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_649 (by omega) (by omega)) else (if h : i < 58735 then checkRangeFast_sound ch2B_pe_chk_650 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_651 (by omega) (by omega))) else (if h : i < 58965 then (if h : i < 58904 then checkRangeFast_sound ch2B_pe_chk_652 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_653 (by omega) (by omega)) else (if h : i < 59036 then checkRangeFast_sound ch2B_pe_chk_654 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_655 (by omega) (by omega))))
                else
                  if h : i < 59461 then
                    (if h : i < 59333 then (if h : i < 59279 then checkRangeFast_sound ch2B_pe_chk_656 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_657 (by omega) (by omega)) else (if h : i < 59398 then checkRangeFast_sound ch2B_pe_chk_658 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_659 (by omega) (by omega)))
                  else
                    (if h : i < 59678 then (if h : i < 59544 then checkRangeFast_sound ch2B_pe_chk_660 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_661 (by omega) (by omega)) else (if h : i < 59791 then checkRangeFast_sound ch2B_pe_chk_662 (by omega) (by omega) else (if h : i < 59856 then checkRangeFast_sound ch2B_pe_chk_663 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_664 (by omega) (by omega))))
              else
                if h : i < 60584 then
                  (if h : i < 60288 then (if h : i < 60061 then (if h : i < 59984 then checkRangeFast_sound ch2B_pe_chk_665 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_666 (by omega) (by omega)) else (if h : i < 60168 then checkRangeFast_sound ch2B_pe_chk_667 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_668 (by omega) (by omega))) else (if h : i < 60430 then (if h : i < 60356 then checkRangeFast_sound ch2B_pe_chk_669 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_670 (by omega) (by omega)) else (if h : i < 60504 then checkRangeFast_sound ch2B_pe_chk_671 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_672 (by omega) (by omega))))
                else
                  if h : i < 60981 then
                    (if h : i < 60759 then (if h : i < 60670 then checkRangeFast_sound ch2B_pe_chk_673 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_674 (by omega) (by omega)) else (if h : i < 60892 then checkRangeFast_sound ch2B_pe_chk_675 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_676 (by omega) (by omega)))
                  else
                    (if h : i < 61124 then (if h : i < 61052 then checkRangeFast_sound ch2B_pe_chk_677 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_678 (by omega) (by omega)) else (if h : i < 61201 then checkRangeFast_sound ch2B_pe_chk_679 (by omega) (by omega) else (if h : i < 61272 then checkRangeFast_sound ch2B_pe_chk_680 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_681 (by omega) (by omega))))
        else
          if h : i < 66625 then
            if h : i < 64189 then
              if h : i < 62740 then
                if h : i < 62000 then
                  (if h : i < 61705 then (if h : i < 61555 then (if h : i < 61448 then checkRangeFast_sound ch2B_pe_chk_682 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_683 (by omega) (by omega)) else (if h : i < 61629 then checkRangeFast_sound ch2B_pe_chk_684 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_685 (by omega) (by omega))) else (if h : i < 61848 then (if h : i < 61781 then checkRangeFast_sound ch2B_pe_chk_686 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_687 (by omega) (by omega)) else (if h : i < 61905 then checkRangeFast_sound ch2B_pe_chk_688 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_689 (by omega) (by omega))))
                else
                  if h : i < 62358 then
                    (if h : i < 62207 then (if h : i < 62124 then checkRangeFast_sound ch2B_pe_chk_690 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_691 (by omega) (by omega)) else (if h : i < 62276 then checkRangeFast_sound ch2B_pe_chk_692 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_693 (by omega) (by omega)))
                  else
                    (if h : i < 62482 then (if h : i < 62434 then checkRangeFast_sound ch2B_pe_chk_694 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_695 (by omega) (by omega)) else (if h : i < 62534 then checkRangeFast_sound ch2B_pe_chk_696 (by omega) (by omega) else (if h : i < 62612 then checkRangeFast_sound ch2B_pe_chk_697 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_698 (by omega) (by omega))))
              else
                if h : i < 63408 then
                  (if h : i < 63077 then (if h : i < 62910 then (if h : i < 62842 then checkRangeFast_sound ch2B_pe_chk_699 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_700 (by omega) (by omega)) else (if h : i < 63018 then checkRangeFast_sound ch2B_pe_chk_701 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_702 (by omega) (by omega))) else (if h : i < 63204 then (if h : i < 63140 then checkRangeFast_sound ch2B_pe_chk_703 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_704 (by omega) (by omega)) else (if h : i < 63299 then checkRangeFast_sound ch2B_pe_chk_705 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_706 (by omega) (by omega))))
                else
                  if h : i < 63733 then
                    (if h : i < 63609 then (if h : i < 63511 then checkRangeFast_sound ch2B_pe_chk_707 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_708 (by omega) (by omega)) else (if h : i < 63679 then checkRangeFast_sound ch2B_pe_chk_709 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_710 (by omega) (by omega)))
                  else
                    (if h : i < 63870 then (if h : i < 63790 then checkRangeFast_sound ch2B_pe_chk_711 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_712 (by omega) (by omega)) else (if h : i < 63979 then checkRangeFast_sound ch2B_pe_chk_713 (by omega) (by omega) else (if h : i < 64102 then checkRangeFast_sound ch2B_pe_chk_714 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_715 (by omega) (by omega))))
            else
              if h : i < 65434 then
                if h : i < 64775 then
                  (if h : i < 64472 then (if h : i < 64307 then (if h : i < 64250 then checkRangeFast_sound ch2B_pe_chk_716 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_717 (by omega) (by omega)) else (if h : i < 64388 then checkRangeFast_sound ch2B_pe_chk_718 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_719 (by omega) (by omega))) else (if h : i < 64658 then (if h : i < 64574 then checkRangeFast_sound ch2B_pe_chk_720 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_721 (by omega) (by omega)) else (if h : i < 64714 then checkRangeFast_sound ch2B_pe_chk_722 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_723 (by omega) (by omega))))
                else
                  if h : i < 65102 then
                    (if h : i < 64925 then (if h : i < 64857 then checkRangeFast_sound ch2B_pe_chk_724 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_725 (by omega) (by omega)) else (if h : i < 64989 then checkRangeFast_sound ch2B_pe_chk_726 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_727 (by omega) (by omega)))
                  else
                    (if h : i < 65247 then (if h : i < 65166 then checkRangeFast_sound ch2B_pe_chk_728 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_729 (by omega) (by omega)) else (if h : i < 65316 then checkRangeFast_sound ch2B_pe_chk_730 (by omega) (by omega) else (if h : i < 65378 then checkRangeFast_sound ch2B_pe_chk_731 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_732 (by omega) (by omega))))
              else
                if h : i < 65988 then
                  (if h : i < 65723 then (if h : i < 65591 then (if h : i < 65522 then checkRangeFast_sound ch2B_pe_chk_733 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_734 (by omega) (by omega)) else (if h : i < 65657 then checkRangeFast_sound ch2B_pe_chk_735 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_736 (by omega) (by omega))) else (if h : i < 65831 then (if h : i < 65781 then checkRangeFast_sound ch2B_pe_chk_737 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_738 (by omega) (by omega)) else (if h : i < 65911 then checkRangeFast_sound ch2B_pe_chk_739 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_740 (by omega) (by omega))))
                else
                  if h : i < 66245 then
                    (if h : i < 66126 then (if h : i < 66061 then checkRangeFast_sound ch2B_pe_chk_741 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_742 (by omega) (by omega)) else (if h : i < 66185 then checkRangeFast_sound ch2B_pe_chk_743 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_744 (by omega) (by omega)))
                  else
                    (if h : i < 66411 then (if h : i < 66335 then checkRangeFast_sound ch2B_pe_chk_745 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_746 (by omega) (by omega)) else (if h : i < 66480 then checkRangeFast_sound ch2B_pe_chk_747 (by omega) (by omega) else (if h : i < 66528 then checkRangeFast_sound ch2B_pe_chk_748 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_749 (by omega) (by omega))))
          else
            if h : i < 69793 then
              if h : i < 68147 then
                if h : i < 67186 then
                  (if h : i < 66917 then (if h : i < 66766 then (if h : i < 66711 then checkRangeFast_sound ch2B_pe_chk_750 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_751 (by omega) (by omega)) else (if h : i < 66822 then checkRangeFast_sound ch2B_pe_chk_752 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_753 (by omega) (by omega))) else (if h : i < 67031 then (if h : i < 66977 then checkRangeFast_sound ch2B_pe_chk_754 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_755 (by omega) (by omega)) else (if h : i < 67120 then checkRangeFast_sound ch2B_pe_chk_756 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_757 (by omega) (by omega))))
                else
                  if h : i < 67522 then
                    (if h : i < 67333 then (if h : i < 67264 then checkRangeFast_sound ch2B_pe_chk_758 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_759 (by omega) (by omega)) else (if h : i < 67422 then checkRangeFast_sound ch2B_pe_chk_760 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_761 (by omega) (by omega)))
                  else
                    (if h : i < 67775 then (if h : i < 67671 then checkRangeFast_sound ch2B_pe_chk_762 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_763 (by omega) (by omega)) else (if h : i < 67878 then checkRangeFast_sound ch2B_pe_chk_764 (by omega) (by omega) else (if h : i < 68025 then checkRangeFast_sound ch2B_pe_chk_765 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_766 (by omega) (by omega))))
              else
                if h : i < 69024 then
                  (if h : i < 68622 then (if h : i < 68401 then (if h : i < 68249 then checkRangeFast_sound ch2B_pe_chk_767 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_768 (by omega) (by omega)) else (if h : i < 68485 then checkRangeFast_sound ch2B_pe_chk_769 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_770 (by omega) (by omega))) else (if h : i < 68806 then (if h : i < 68711 then checkRangeFast_sound ch2B_pe_chk_771 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_772 (by omega) (by omega)) else (if h : i < 68929 then checkRangeFast_sound ch2B_pe_chk_773 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_774 (by omega) (by omega))))
                else
                  if h : i < 69392 then
                    (if h : i < 69226 then (if h : i < 69111 then checkRangeFast_sound ch2B_pe_chk_775 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_776 (by omega) (by omega)) else (if h : i < 69319 then checkRangeFast_sound ch2B_pe_chk_777 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_778 (by omega) (by omega)))
                  else
                    (if h : i < 69590 then (if h : i < 69461 then checkRangeFast_sound ch2B_pe_chk_779 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_780 (by omega) (by omega)) else (if h : i < 69654 then checkRangeFast_sound ch2B_pe_chk_781 (by omega) (by omega) else (if h : i < 69720 then checkRangeFast_sound ch2B_pe_chk_782 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_783 (by omega) (by omega))))
            else
              if h : i < 71106 then
                if h : i < 70457 then
                  (if h : i < 70129 then (if h : i < 70014 then (if h : i < 69886 then checkRangeFast_sound ch2B_pe_chk_784 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_785 (by omega) (by omega)) else (if h : i < 70062 then checkRangeFast_sound ch2B_pe_chk_786 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_787 (by omega) (by omega))) else (if h : i < 70279 then (if h : i < 70196 then checkRangeFast_sound ch2B_pe_chk_788 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_789 (by omega) (by omega)) else (if h : i < 70390 then checkRangeFast_sound ch2B_pe_chk_790 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_791 (by omega) (by omega))))
                else
                  if h : i < 70716 then
                    (if h : i < 70578 then (if h : i < 70517 then checkRangeFast_sound ch2B_pe_chk_792 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_793 (by omega) (by omega)) else (if h : i < 70647 then checkRangeFast_sound ch2B_pe_chk_794 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_795 (by omega) (by omega)))
                  else
                    (if h : i < 70924 then (if h : i < 70820 then checkRangeFast_sound ch2B_pe_chk_796 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_797 (by omega) (by omega)) else (if h : i < 70984 then checkRangeFast_sound ch2B_pe_chk_798 (by omega) (by omega) else (if h : i < 71041 then checkRangeFast_sound ch2B_pe_chk_799 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_800 (by omega) (by omega))))
              else
                if h : i < 71719 then
                  if h : i < 71422 then
                    (if h : i < 71221 then (if h : i < 71166 then checkRangeFast_sound ch2B_pe_chk_801 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_802 (by omega) (by omega)) else (if h : i < 71318 then checkRangeFast_sound ch2B_pe_chk_803 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_804 (by omega) (by omega)))
                  else
                    (if h : i < 71534 then (if h : i < 71466 then checkRangeFast_sound ch2B_pe_chk_805 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_806 (by omega) (by omega)) else (if h : i < 71602 then checkRangeFast_sound ch2B_pe_chk_807 (by omega) (by omega) else (if h : i < 71658 then checkRangeFast_sound ch2B_pe_chk_808 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_809 (by omega) (by omega))))
                else
                  if h : i < 72073 then
                    (if h : i < 71910 then (if h : i < 71792 then checkRangeFast_sound ch2B_pe_chk_810 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_811 (by omega) (by omega)) else (if h : i < 72001 then checkRangeFast_sound ch2B_pe_chk_812 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_813 (by omega) (by omega)))
                  else
                    (if h : i < 72200 then (if h : i < 72132 then checkRangeFast_sound ch2B_pe_chk_814 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_815 (by omega) (by omega)) else (if h : i < 72256 then checkRangeFast_sound ch2B_pe_chk_816 (by omega) (by omega) else (if h : i < 72314 then checkRangeFast_sound ch2B_pe_chk_817 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_818 (by omega) (by omega))))
      else
        if h : i < 82100 then
          if h : i < 77112 then
            if h : i < 74914 then
              if h : i < 73611 then
                if h : i < 72962 then
                  (if h : i < 72703 then (if h : i < 72568 then (if h : i < 72492 then checkRangeFast_sound ch2B_pe_chk_819 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_820 (by omega) (by omega)) else (if h : i < 72636 then checkRangeFast_sound ch2B_pe_chk_821 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_822 (by omega) (by omega))) else (if h : i < 72817 then (if h : i < 72763 then checkRangeFast_sound ch2B_pe_chk_823 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_824 (by omega) (by omega)) else (if h : i < 72887 then checkRangeFast_sound ch2B_pe_chk_825 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_826 (by omega) (by omega))))
                else
                  if h : i < 73300 then
                    (if h : i < 73162 then (if h : i < 73054 then checkRangeFast_sound ch2B_pe_chk_827 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_828 (by omega) (by omega)) else (if h : i < 73229 then checkRangeFast_sound ch2B_pe_chk_829 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_830 (by omega) (by omega)))
                  else
                    (if h : i < 73408 then (if h : i < 73360 then checkRangeFast_sound ch2B_pe_chk_831 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_832 (by omega) (by omega)) else (if h : i < 73481 then checkRangeFast_sound ch2B_pe_chk_833 (by omega) (by omega) else (if h : i < 73534 then checkRangeFast_sound ch2B_pe_chk_834 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_835 (by omega) (by omega))))
              else
                if h : i < 74232 then
                  (if h : i < 73948 then (if h : i < 73803 then (if h : i < 73729 then checkRangeFast_sound ch2B_pe_chk_836 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_837 (by omega) (by omega)) else (if h : i < 73892 then checkRangeFast_sound ch2B_pe_chk_838 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_839 (by omega) (by omega))) else (if h : i < 74063 then (if h : i < 74017 then checkRangeFast_sound ch2B_pe_chk_840 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_841 (by omega) (by omega)) else (if h : i < 74120 then checkRangeFast_sound ch2B_pe_chk_842 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_843 (by omega) (by omega))))
                else
                  if h : i < 74553 then
                    (if h : i < 74435 then (if h : i < 74370 then checkRangeFast_sound ch2B_pe_chk_844 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_845 (by omega) (by omega)) else (if h : i < 74492 then checkRangeFast_sound ch2B_pe_chk_846 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_847 (by omega) (by omega)))
                  else
                    (if h : i < 74644 then (if h : i < 74598 then checkRangeFast_sound ch2B_pe_chk_848 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_849 (by omega) (by omega)) else (if h : i < 74710 then checkRangeFast_sound ch2B_pe_chk_850 (by omega) (by omega) else (if h : i < 74856 then checkRangeFast_sound ch2B_pe_chk_851 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_852 (by omega) (by omega))))
            else
              if h : i < 75971 then
                if h : i < 75435 then
                  (if h : i < 75125 then (if h : i < 75030 then (if h : i < 74976 then checkRangeFast_sound ch2B_pe_chk_853 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_854 (by omega) (by omega)) else (if h : i < 75070 then checkRangeFast_sound ch2B_pe_chk_855 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_856 (by omega) (by omega))) else (if h : i < 75311 then (if h : i < 75203 then checkRangeFast_sound ch2B_pe_chk_857 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_858 (by omega) (by omega)) else (if h : i < 75378 then checkRangeFast_sound ch2B_pe_chk_859 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_860 (by omega) (by omega))))
                else
                  if h : i < 75662 then
                    (if h : i < 75524 then (if h : i < 75472 then checkRangeFast_sound ch2B_pe_chk_861 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_862 (by omega) (by omega)) else (if h : i < 75574 then checkRangeFast_sound ch2B_pe_chk_863 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_864 (by omega) (by omega)))
                  else
                    (if h : i < 75817 then (if h : i < 75751 then checkRangeFast_sound ch2B_pe_chk_865 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_866 (by omega) (by omega)) else (if h : i < 75862 then checkRangeFast_sound ch2B_pe_chk_867 (by omega) (by omega) else (if h : i < 75922 then checkRangeFast_sound ch2B_pe_chk_868 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_869 (by omega) (by omega))))
              else
                if h : i < 76536 then
                  (if h : i < 76261 then (if h : i < 76142 then (if h : i < 76053 then checkRangeFast_sound ch2B_pe_chk_870 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_871 (by omega) (by omega)) else (if h : i < 76208 then checkRangeFast_sound ch2B_pe_chk_872 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_873 (by omega) (by omega))) else (if h : i < 76371 then (if h : i < 76321 then checkRangeFast_sound ch2B_pe_chk_874 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_875 (by omega) (by omega)) else (if h : i < 76443 then checkRangeFast_sound ch2B_pe_chk_876 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_877 (by omega) (by omega))))
                else
                  if h : i < 76780 then
                    (if h : i < 76656 then (if h : i < 76595 then checkRangeFast_sound ch2B_pe_chk_878 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_879 (by omega) (by omega)) else (if h : i < 76711 then checkRangeFast_sound ch2B_pe_chk_880 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_881 (by omega) (by omega)))
                  else
                    (if h : i < 76927 then (if h : i < 76869 then checkRangeFast_sound ch2B_pe_chk_882 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_883 (by omega) (by omega)) else (if h : i < 76993 then checkRangeFast_sound ch2B_pe_chk_884 (by omega) (by omega) else (if h : i < 77051 then checkRangeFast_sound ch2B_pe_chk_885 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_886 (by omega) (by omega))))
          else
            if h : i < 79974 then
              if h : i < 78609 then
                if h : i < 77770 then
                  (if h : i < 77464 then (if h : i < 77300 then (if h : i < 77230 then checkRangeFast_sound ch2B_pe_chk_887 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_888 (by omega) (by omega)) else (if h : i < 77369 then checkRangeFast_sound ch2B_pe_chk_889 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_890 (by omega) (by omega))) else (if h : i < 77592 then (if h : i < 77529 then checkRangeFast_sound ch2B_pe_chk_891 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_892 (by omega) (by omega)) else (if h : i < 77700 then checkRangeFast_sound ch2B_pe_chk_893 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_894 (by omega) (by omega))))
                else
                  if h : i < 78145 then
                    (if h : i < 77932 then (if h : i < 77861 then checkRangeFast_sound ch2B_pe_chk_895 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_896 (by omega) (by omega)) else (if h : i < 78038 then checkRangeFast_sound ch2B_pe_chk_897 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_898 (by omega) (by omega)))
                  else
                    (if h : i < 78365 then (if h : i < 78280 then checkRangeFast_sound ch2B_pe_chk_899 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_900 (by omega) (by omega)) else (if h : i < 78459 then checkRangeFast_sound ch2B_pe_chk_901 (by omega) (by omega) else (if h : i < 78558 then checkRangeFast_sound ch2B_pe_chk_902 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_903 (by omega) (by omega))))
              else
                if h : i < 79310 then
                  (if h : i < 78979 then (if h : i < 78790 then (if h : i < 78705 then checkRangeFast_sound ch2B_pe_chk_904 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_905 (by omega) (by omega)) else (if h : i < 78861 then checkRangeFast_sound ch2B_pe_chk_906 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_907 (by omega) (by omega))) else (if h : i < 79155 then (if h : i < 79034 then checkRangeFast_sound ch2B_pe_chk_908 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_909 (by omega) (by omega)) else (if h : i < 79273 then checkRangeFast_sound ch2B_pe_chk_910 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_911 (by omega) (by omega))))
                else
                  if h : i < 79625 then
                    (if h : i < 79466 then (if h : i < 79383 then checkRangeFast_sound ch2B_pe_chk_912 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_913 (by omega) (by omega)) else (if h : i < 79567 then checkRangeFast_sound ch2B_pe_chk_914 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_915 (by omega) (by omega)))
                  else
                    (if h : i < 79747 then (if h : i < 79685 then checkRangeFast_sound ch2B_pe_chk_916 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_917 (by omega) (by omega)) else (if h : i < 79843 then checkRangeFast_sound ch2B_pe_chk_918 (by omega) (by omega) else (if h : i < 79931 then checkRangeFast_sound ch2B_pe_chk_919 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_920 (by omega) (by omega))))
            else
              if h : i < 81067 then
                if h : i < 80475 then
                  (if h : i < 80230 then (if h : i < 80069 then (if h : i < 79998 then checkRangeFast_sound ch2B_pe_chk_921 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_922 (by omega) (by omega)) else (if h : i < 80136 then checkRangeFast_sound ch2B_pe_chk_923 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_924 (by omega) (by omega))) else (if h : i < 80366 then (if h : i < 80301 then checkRangeFast_sound ch2B_pe_chk_925 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_926 (by omega) (by omega)) else (if h : i < 80401 then checkRangeFast_sound ch2B_pe_chk_927 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_928 (by omega) (by omega))))
                else
                  if h : i < 80795 then
                    (if h : i < 80610 then (if h : i < 80535 then checkRangeFast_sound ch2B_pe_chk_929 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_930 (by omega) (by omega)) else (if h : i < 80701 then checkRangeFast_sound ch2B_pe_chk_931 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_932 (by omega) (by omega)))
                  else
                    (if h : i < 80885 then (if h : i < 80825 then checkRangeFast_sound ch2B_pe_chk_933 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_934 (by omega) (by omega)) else (if h : i < 80947 then checkRangeFast_sound ch2B_pe_chk_935 (by omega) (by omega) else (if h : i < 81015 then checkRangeFast_sound ch2B_pe_chk_936 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_937 (by omega) (by omega))))
              else
                if h : i < 81576 then
                  (if h : i < 81343 then (if h : i < 81242 then (if h : i < 81144 then checkRangeFast_sound ch2B_pe_chk_938 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_939 (by omega) (by omega)) else (if h : i < 81277 then checkRangeFast_sound ch2B_pe_chk_940 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_941 (by omega) (by omega))) else (if h : i < 81468 then (if h : i < 81405 then checkRangeFast_sound ch2B_pe_chk_942 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_943 (by omega) (by omega)) else (if h : i < 81521 then checkRangeFast_sound ch2B_pe_chk_944 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_945 (by omega) (by omega))))
                else
                  if h : i < 81865 then
                    (if h : i < 81756 then (if h : i < 81661 then checkRangeFast_sound ch2B_pe_chk_946 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_947 (by omega) (by omega)) else (if h : i < 81788 then checkRangeFast_sound ch2B_pe_chk_948 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_949 (by omega) (by omega)))
                  else
                    (if h : i < 81978 then (if h : i < 81920 then checkRangeFast_sound ch2B_pe_chk_950 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_951 (by omega) (by omega)) else (if h : i < 82023 then checkRangeFast_sound ch2B_pe_chk_952 (by omega) (by omega) else (if h : i < 82054 then checkRangeFast_sound ch2B_pe_chk_953 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_954 (by omega) (by omega))))
        else
          if h : i < 86634 then
            if h : i < 84315 then
              if h : i < 83167 then
                if h : i < 82587 then
                  (if h : i < 82371 then (if h : i < 82272 then (if h : i < 82196 then checkRangeFast_sound ch2B_pe_chk_955 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_956 (by omega) (by omega)) else (if h : i < 82302 then checkRangeFast_sound ch2B_pe_chk_957 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_958 (by omega) (by omega))) else (if h : i < 82496 then (if h : i < 82431 then checkRangeFast_sound ch2B_pe_chk_959 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_960 (by omega) (by omega)) else (if h : i < 82543 then checkRangeFast_sound ch2B_pe_chk_961 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_962 (by omega) (by omega))))
                else
                  if h : i < 82902 then
                    (if h : i < 82739 then (if h : i < 82645 then checkRangeFast_sound ch2B_pe_chk_963 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_964 (by omega) (by omega)) else (if h : i < 82819 then checkRangeFast_sound ch2B_pe_chk_965 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_966 (by omega) (by omega)))
                  else
                    (if h : i < 83035 then (if h : i < 82973 then checkRangeFast_sound ch2B_pe_chk_967 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_968 (by omega) (by omega)) else (if h : i < 83081 then checkRangeFast_sound ch2B_pe_chk_969 (by omega) (by omega) else (if h : i < 83125 then checkRangeFast_sound ch2B_pe_chk_970 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_971 (by omega) (by omega))))
              else
                if h : i < 83703 then
                  (if h : i < 83461 then (if h : i < 83320 then (if h : i < 83237 then checkRangeFast_sound ch2B_pe_chk_972 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_973 (by omega) (by omega)) else (if h : i < 83400 then checkRangeFast_sound ch2B_pe_chk_974 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_975 (by omega) (by omega))) else (if h : i < 83600 then (if h : i < 83530 then checkRangeFast_sound ch2B_pe_chk_976 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_977 (by omega) (by omega)) else (if h : i < 83652 then checkRangeFast_sound ch2B_pe_chk_978 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_979 (by omega) (by omega))))
                else
                  if h : i < 83984 then
                    (if h : i < 83821 then (if h : i < 83761 then checkRangeFast_sound ch2B_pe_chk_980 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_981 (by omega) (by omega)) else (if h : i < 83896 then checkRangeFast_sound ch2B_pe_chk_982 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_983 (by omega) (by omega)))
                  else
                    (if h : i < 84125 then (if h : i < 84047 then checkRangeFast_sound ch2B_pe_chk_984 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_985 (by omega) (by omega)) else (if h : i < 84216 then checkRangeFast_sound ch2B_pe_chk_986 (by omega) (by omega) else (if h : i < 84268 then checkRangeFast_sound ch2B_pe_chk_987 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_988 (by omega) (by omega))))
            else
              if h : i < 85528 then
                if h : i < 84896 then
                  (if h : i < 84544 then (if h : i < 84421 then (if h : i < 84369 then checkRangeFast_sound ch2B_pe_chk_989 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_990 (by omega) (by omega)) else (if h : i < 84467 then checkRangeFast_sound ch2B_pe_chk_991 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_992 (by omega) (by omega))) else (if h : i < 84726 then (if h : i < 84624 then checkRangeFast_sound ch2B_pe_chk_993 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_994 (by omega) (by omega)) else (if h : i < 84820 then checkRangeFast_sound ch2B_pe_chk_995 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_996 (by omega) (by omega))))
                else
                  if h : i < 85093 then
                    (if h : i < 85000 then (if h : i < 84945 then checkRangeFast_sound ch2B_pe_chk_997 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_998 (by omega) (by omega)) else (if h : i < 85050 then checkRangeFast_sound ch2B_pe_chk_999 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1000 (by omega) (by omega)))
                  else
                    (if h : i < 85267 then (if h : i < 85173 then checkRangeFast_sound ch2B_pe_chk_1001 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1002 (by omega) (by omega)) else (if h : i < 85377 then checkRangeFast_sound ch2B_pe_chk_1003 (by omega) (by omega) else (if h : i < 85461 then checkRangeFast_sound ch2B_pe_chk_1004 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1005 (by omega) (by omega))))
              else
                if h : i < 86071 then
                  (if h : i < 85727 then (if h : i < 85626 then (if h : i < 85575 then checkRangeFast_sound ch2B_pe_chk_1006 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1007 (by omega) (by omega)) else (if h : i < 85670 then checkRangeFast_sound ch2B_pe_chk_1008 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1009 (by omega) (by omega))) else (if h : i < 85893 then (if h : i < 85793 then checkRangeFast_sound ch2B_pe_chk_1010 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1011 (by omega) (by omega)) else (if h : i < 86008 then checkRangeFast_sound ch2B_pe_chk_1012 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1013 (by omega) (by omega))))
                else
                  if h : i < 86280 then
                    (if h : i < 86172 then (if h : i < 86125 then checkRangeFast_sound ch2B_pe_chk_1014 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1015 (by omega) (by omega)) else (if h : i < 86232 then checkRangeFast_sound ch2B_pe_chk_1016 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1017 (by omega) (by omega)))
                  else
                    (if h : i < 86458 then (if h : i < 86364 then checkRangeFast_sound ch2B_pe_chk_1018 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1019 (by omega) (by omega)) else (if h : i < 86528 then checkRangeFast_sound ch2B_pe_chk_1020 (by omega) (by omega) else (if h : i < 86589 then checkRangeFast_sound ch2B_pe_chk_1021 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1022 (by omega) (by omega))))
          else
            if h : i < 88789 then
              if h : i < 87655 then
                if h : i < 87126 then
                  (if h : i < 86843 then (if h : i < 86724 then (if h : i < 86678 then checkRangeFast_sound ch2B_pe_chk_1023 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1024 (by omega) (by omega)) else (if h : i < 86771 then checkRangeFast_sound ch2B_pe_chk_1025 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1026 (by omega) (by omega))) else (if h : i < 87010 then (if h : i < 86941 then checkRangeFast_sound ch2B_pe_chk_1027 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1028 (by omega) (by omega)) else (if h : i < 87062 then checkRangeFast_sound ch2B_pe_chk_1029 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1030 (by omega) (by omega))))
                else
                  if h : i < 87374 then
                    (if h : i < 87230 then (if h : i < 87170 then checkRangeFast_sound ch2B_pe_chk_1031 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1032 (by omega) (by omega)) else (if h : i < 87308 then checkRangeFast_sound ch2B_pe_chk_1033 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1034 (by omega) (by omega)))
                  else
                    (if h : i < 87491 then (if h : i < 87436 then checkRangeFast_sound ch2B_pe_chk_1035 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1036 (by omega) (by omega)) else (if h : i < 87554 then checkRangeFast_sound ch2B_pe_chk_1037 (by omega) (by omega) else (if h : i < 87600 then checkRangeFast_sound ch2B_pe_chk_1038 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1039 (by omega) (by omega))))
              else
                if h : i < 88207 then
                  (if h : i < 87922 then (if h : i < 87804 then (if h : i < 87744 then checkRangeFast_sound ch2B_pe_chk_1040 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1041 (by omega) (by omega)) else (if h : i < 87867 then checkRangeFast_sound ch2B_pe_chk_1042 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1043 (by omega) (by omega))) else (if h : i < 88067 then (if h : i < 87980 then checkRangeFast_sound ch2B_pe_chk_1044 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1045 (by omega) (by omega)) else (if h : i < 88135 then checkRangeFast_sound ch2B_pe_chk_1046 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1047 (by omega) (by omega))))
                else
                  if h : i < 88468 then
                    (if h : i < 88312 then (if h : i < 88262 then checkRangeFast_sound ch2B_pe_chk_1048 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1049 (by omega) (by omega)) else (if h : i < 88399 then checkRangeFast_sound ch2B_pe_chk_1050 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1051 (by omega) (by omega)))
                  else
                    (if h : i < 88597 then (if h : i < 88526 then checkRangeFast_sound ch2B_pe_chk_1052 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1053 (by omega) (by omega)) else (if h : i < 88678 then checkRangeFast_sound ch2B_pe_chk_1054 (by omega) (by omega) else (if h : i < 88730 then checkRangeFast_sound ch2B_pe_chk_1055 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1056 (by omega) (by omega))))
            else
              if h : i < 90135 then
                if h : i < 89458 then
                  (if h : i < 89104 then (if h : i < 88945 then (if h : i < 88863 then checkRangeFast_sound ch2B_pe_chk_1057 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1058 (by omega) (by omega)) else (if h : i < 89012 then checkRangeFast_sound ch2B_pe_chk_1059 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1060 (by omega) (by omega))) else (if h : i < 89320 then (if h : i < 89205 then checkRangeFast_sound ch2B_pe_chk_1061 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1062 (by omega) (by omega)) else (if h : i < 89375 then checkRangeFast_sound ch2B_pe_chk_1063 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1064 (by omega) (by omega))))
                else
                  if h : i < 89737 then
                    (if h : i < 89582 then (if h : i < 89545 then checkRangeFast_sound ch2B_pe_chk_1065 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1066 (by omega) (by omega)) else (if h : i < 89700 then checkRangeFast_sound ch2B_pe_chk_1067 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1068 (by omega) (by omega)))
                  else
                    (if h : i < 89928 then (if h : i < 89842 then checkRangeFast_sound ch2B_pe_chk_1069 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1070 (by omega) (by omega)) else (if h : i < 89960 then checkRangeFast_sound ch2B_pe_chk_1071 (by omega) (by omega) else (if h : i < 90050 then checkRangeFast_sound ch2B_pe_chk_1072 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1073 (by omega) (by omega))))
              else
                if h : i < 90769 then
                  if h : i < 90438 then
                    (if h : i < 90255 then (if h : i < 90190 then checkRangeFast_sound ch2B_pe_chk_1074 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1075 (by omega) (by omega)) else (if h : i < 90332 then checkRangeFast_sound ch2B_pe_chk_1076 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1077 (by omega) (by omega)))
                  else
                    (if h : i < 90553 then (if h : i < 90480 then checkRangeFast_sound ch2B_pe_chk_1078 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1079 (by omega) (by omega)) else (if h : i < 90608 then checkRangeFast_sound ch2B_pe_chk_1080 (by omega) (by omega) else (if h : i < 90675 then checkRangeFast_sound ch2B_pe_chk_1081 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1082 (by omega) (by omega))))
                else
                  if h : i < 90998 then
                    (if h : i < 90893 then (if h : i < 90831 then checkRangeFast_sound ch2B_pe_chk_1083 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1084 (by omega) (by omega)) else (if h : i < 90940 then checkRangeFast_sound ch2B_pe_chk_1085 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1086 (by omega) (by omega)))
                  else
                    (if h : i < 91169 then (if h : i < 91082 then checkRangeFast_sound ch2B_pe_chk_1087 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1088 (by omega) (by omega)) else (if h : i < 91212 then checkRangeFast_sound ch2B_pe_chk_1089 (by omega) (by omega) else (if h : i < 91258 then checkRangeFast_sound ch2B_pe_chk_1090 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1091 (by omega) (by omega))))

private theorem ch2B_pe_all_2 : ∀ i, 91306 ≤ i → i < 126558 → (checkPEdgeByVStepAt ch2B_Mv ch2B_pools ch2B_vStep ch2B_peByP1) i = true := fun i hlo hi =>
      if h : i < 107829 then
        if h : i < 98947 then
          if h : i < 95071 then
            if h : i < 93170 then
              if h : i < 92231 then
                if h : i < 91744 then
                  (if h : i < 91585 then (if h : i < 91408 then (if h : i < 91347 then checkRangeFast_sound ch2B_pe_chk_1092 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1093 (by omega) (by omega)) else (if h : i < 91493 then checkRangeFast_sound ch2B_pe_chk_1094 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1095 (by omega) (by omega))) else (if h : i < 91652 then (if h : i < 91615 then checkRangeFast_sound ch2B_pe_chk_1096 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1097 (by omega) (by omega)) else (if h : i < 91700 then checkRangeFast_sound ch2B_pe_chk_1098 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1099 (by omega) (by omega))))
                else
                  if h : i < 92033 then
                    (if h : i < 91859 then (if h : i < 91791 then checkRangeFast_sound ch2B_pe_chk_1100 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1101 (by omega) (by omega)) else (if h : i < 91949 then checkRangeFast_sound ch2B_pe_chk_1102 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1103 (by omega) (by omega)))
                  else
                    (if h : i < 92113 then (if h : i < 92065 then checkRangeFast_sound ch2B_pe_chk_1104 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1105 (by omega) (by omega)) else (if h : i < 92154 then checkRangeFast_sound ch2B_pe_chk_1106 (by omega) (by omega) else (if h : i < 92181 then checkRangeFast_sound ch2B_pe_chk_1107 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1108 (by omega) (by omega))))
              else
                if h : i < 92666 then
                  (if h : i < 92515 then (if h : i < 92365 then (if h : i < 92287 then checkRangeFast_sound ch2B_pe_chk_1109 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1110 (by omega) (by omega)) else (if h : i < 92447 then checkRangeFast_sound ch2B_pe_chk_1111 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1112 (by omega) (by omega))) else (if h : i < 92589 then (if h : i < 92544 then checkRangeFast_sound ch2B_pe_chk_1113 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1114 (by omega) (by omega)) else (if h : i < 92628 then checkRangeFast_sound ch2B_pe_chk_1115 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1116 (by omega) (by omega))))
                else
                  if h : i < 92935 then
                    (if h : i < 92769 then (if h : i < 92715 then checkRangeFast_sound ch2B_pe_chk_1117 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1118 (by omega) (by omega)) else (if h : i < 92836 then checkRangeFast_sound ch2B_pe_chk_1119 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1120 (by omega) (by omega)))
                  else
                    (if h : i < 93040 then (if h : i < 93013 then checkRangeFast_sound ch2B_pe_chk_1121 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1122 (by omega) (by omega)) else (if h : i < 93094 then checkRangeFast_sound ch2B_pe_chk_1123 (by omega) (by omega) else (if h : i < 93130 then checkRangeFast_sound ch2B_pe_chk_1124 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1125 (by omega) (by omega))))
            else
              if h : i < 94148 then
                if h : i < 93639 then
                  (if h : i < 93387 then (if h : i < 93271 then (if h : i < 93221 then checkRangeFast_sound ch2B_pe_chk_1126 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1127 (by omega) (by omega)) else (if h : i < 93329 then checkRangeFast_sound ch2B_pe_chk_1128 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1129 (by omega) (by omega))) else (if h : i < 93559 then (if h : i < 93478 then checkRangeFast_sound ch2B_pe_chk_1130 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1131 (by omega) (by omega)) else (if h : i < 93591 then checkRangeFast_sound ch2B_pe_chk_1132 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1133 (by omega) (by omega))))
                else
                  if h : i < 93823 then
                    (if h : i < 93716 then (if h : i < 93676 then checkRangeFast_sound ch2B_pe_chk_1134 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1135 (by omega) (by omega)) else (if h : i < 93768 then checkRangeFast_sound ch2B_pe_chk_1136 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1137 (by omega) (by omega)))
                  else
                    (if h : i < 93932 then (if h : i < 93873 then checkRangeFast_sound ch2B_pe_chk_1138 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1139 (by omega) (by omega)) else (if h : i < 94005 then checkRangeFast_sound ch2B_pe_chk_1140 (by omega) (by omega) else (if h : i < 94090 then checkRangeFast_sound ch2B_pe_chk_1141 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1142 (by omega) (by omega))))
              else
                if h : i < 94555 then
                  (if h : i < 94345 then (if h : i < 94255 then (if h : i < 94207 then checkRangeFast_sound ch2B_pe_chk_1143 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1144 (by omega) (by omega)) else (if h : i < 94293 then checkRangeFast_sound ch2B_pe_chk_1145 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1146 (by omega) (by omega))) else (if h : i < 94452 then (if h : i < 94402 then checkRangeFast_sound ch2B_pe_chk_1147 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1148 (by omega) (by omega)) else (if h : i < 94498 then checkRangeFast_sound ch2B_pe_chk_1149 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1150 (by omega) (by omega))))
                else
                  if h : i < 94811 then
                    (if h : i < 94698 then (if h : i < 94618 then checkRangeFast_sound ch2B_pe_chk_1151 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1152 (by omega) (by omega)) else (if h : i < 94762 then checkRangeFast_sound ch2B_pe_chk_1153 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1154 (by omega) (by omega)))
                  else
                    (if h : i < 94895 then (if h : i < 94850 then checkRangeFast_sound ch2B_pe_chk_1155 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1156 (by omega) (by omega)) else (if h : i < 94958 then checkRangeFast_sound ch2B_pe_chk_1157 (by omega) (by omega) else (if h : i < 95013 then checkRangeFast_sound ch2B_pe_chk_1158 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1159 (by omega) (by omega))))
          else
            if h : i < 97020 then
              if h : i < 95998 then
                if h : i < 95501 then
                  (if h : i < 95278 then (if h : i < 95155 then (if h : i < 95110 then checkRangeFast_sound ch2B_pe_chk_1160 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1161 (by omega) (by omega)) else (if h : i < 95206 then checkRangeFast_sound ch2B_pe_chk_1162 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1163 (by omega) (by omega))) else (if h : i < 95403 then (if h : i < 95356 then checkRangeFast_sound ch2B_pe_chk_1164 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1165 (by omega) (by omega)) else (if h : i < 95454 then checkRangeFast_sound ch2B_pe_chk_1166 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1167 (by omega) (by omega))))
                else
                  if h : i < 95712 then
                    (if h : i < 95618 then (if h : i < 95555 then checkRangeFast_sound ch2B_pe_chk_1168 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1169 (by omega) (by omega)) else (if h : i < 95671 then checkRangeFast_sound ch2B_pe_chk_1170 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1171 (by omega) (by omega)))
                  else
                    (if h : i < 95807 then (if h : i < 95758 then checkRangeFast_sound ch2B_pe_chk_1172 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1173 (by omega) (by omega)) else (if h : i < 95856 then checkRangeFast_sound ch2B_pe_chk_1174 (by omega) (by omega) else (if h : i < 95925 then checkRangeFast_sound ch2B_pe_chk_1175 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1176 (by omega) (by omega))))
              else
                if h : i < 96443 then
                  (if h : i < 96265 then (if h : i < 96129 then (if h : i < 96078 then checkRangeFast_sound ch2B_pe_chk_1177 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1178 (by omega) (by omega)) else (if h : i < 96201 then checkRangeFast_sound ch2B_pe_chk_1179 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1180 (by omega) (by omega))) else (if h : i < 96359 then (if h : i < 96314 then checkRangeFast_sound ch2B_pe_chk_1181 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1182 (by omega) (by omega)) else (if h : i < 96399 then checkRangeFast_sound ch2B_pe_chk_1183 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1184 (by omega) (by omega))))
                else
                  if h : i < 96742 then
                    (if h : i < 96566 then (if h : i < 96500 then checkRangeFast_sound ch2B_pe_chk_1185 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1186 (by omega) (by omega)) else (if h : i < 96642 then checkRangeFast_sound ch2B_pe_chk_1187 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1188 (by omega) (by omega)))
                  else
                    (if h : i < 96880 then (if h : i < 96822 then checkRangeFast_sound ch2B_pe_chk_1189 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1190 (by omega) (by omega)) else (if h : i < 96936 then checkRangeFast_sound ch2B_pe_chk_1191 (by omega) (by omega) else (if h : i < 96976 then checkRangeFast_sound ch2B_pe_chk_1192 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1193 (by omega) (by omega))))
            else
              if h : i < 98022 then
                if h : i < 97518 then
                  (if h : i < 97298 then (if h : i < 97108 then (if h : i < 97059 then checkRangeFast_sound ch2B_pe_chk_1194 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1195 (by omega) (by omega)) else (if h : i < 97182 then checkRangeFast_sound ch2B_pe_chk_1196 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1197 (by omega) (by omega))) else (if h : i < 97430 then (if h : i < 97374 then checkRangeFast_sound ch2B_pe_chk_1198 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1199 (by omega) (by omega)) else (if h : i < 97473 then checkRangeFast_sound ch2B_pe_chk_1200 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1201 (by omega) (by omega))))
                else
                  if h : i < 97726 then
                    (if h : i < 97604 then (if h : i < 97557 then checkRangeFast_sound ch2B_pe_chk_1202 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1203 (by omega) (by omega)) else (if h : i < 97656 then checkRangeFast_sound ch2B_pe_chk_1204 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1205 (by omega) (by omega)))
                  else
                    (if h : i < 97885 then (if h : i < 97829 then checkRangeFast_sound ch2B_pe_chk_1206 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1207 (by omega) (by omega)) else (if h : i < 97942 then checkRangeFast_sound ch2B_pe_chk_1208 (by omega) (by omega) else (if h : i < 97984 then checkRangeFast_sound ch2B_pe_chk_1209 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1210 (by omega) (by omega))))
              else
                if h : i < 98476 then
                  (if h : i < 98269 then (if h : i < 98114 then (if h : i < 98070 then checkRangeFast_sound ch2B_pe_chk_1211 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1212 (by omega) (by omega)) else (if h : i < 98173 then checkRangeFast_sound ch2B_pe_chk_1213 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1214 (by omega) (by omega))) else (if h : i < 98381 then (if h : i < 98326 then checkRangeFast_sound ch2B_pe_chk_1215 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1216 (by omega) (by omega)) else (if h : i < 98432 then checkRangeFast_sound ch2B_pe_chk_1217 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1218 (by omega) (by omega))))
                else
                  if h : i < 98696 then
                    (if h : i < 98574 then (if h : i < 98527 then checkRangeFast_sound ch2B_pe_chk_1219 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1220 (by omega) (by omega)) else (if h : i < 98630 then checkRangeFast_sound ch2B_pe_chk_1221 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1222 (by omega) (by omega)))
                  else
                    (if h : i < 98802 then (if h : i < 98752 then checkRangeFast_sound ch2B_pe_chk_1223 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1224 (by omega) (by omega)) else (if h : i < 98858 then checkRangeFast_sound ch2B_pe_chk_1225 (by omega) (by omega) else (if h : i < 98904 then checkRangeFast_sound ch2B_pe_chk_1226 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1227 (by omega) (by omega))))
        else
          if h : i < 103615 then
            if h : i < 101244 then
              if h : i < 99894 then
                if h : i < 99395 then
                  (if h : i < 99173 then (if h : i < 99060 then (if h : i < 98992 then checkRangeFast_sound ch2B_pe_chk_1228 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1229 (by omega) (by omega)) else (if h : i < 99120 then checkRangeFast_sound ch2B_pe_chk_1230 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1231 (by omega) (by omega))) else (if h : i < 99277 then (if h : i < 99232 then checkRangeFast_sound ch2B_pe_chk_1232 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1233 (by omega) (by omega)) else (if h : i < 99317 then checkRangeFast_sound ch2B_pe_chk_1234 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1235 (by omega) (by omega))))
                else
                  if h : i < 99603 then
                    (if h : i < 99519 then (if h : i < 99454 then checkRangeFast_sound ch2B_pe_chk_1236 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1237 (by omega) (by omega)) else (if h : i < 99565 then checkRangeFast_sound ch2B_pe_chk_1238 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1239 (by omega) (by omega)))
                  else
                    (if h : i < 99743 then (if h : i < 99680 then checkRangeFast_sound ch2B_pe_chk_1240 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1241 (by omega) (by omega)) else (if h : i < 99788 then checkRangeFast_sound ch2B_pe_chk_1242 (by omega) (by omega) else (if h : i < 99830 then checkRangeFast_sound ch2B_pe_chk_1243 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1244 (by omega) (by omega))))
              else
                if h : i < 100397 then
                  (if h : i < 100132 then (if h : i < 100009 then (if h : i < 99955 then checkRangeFast_sound ch2B_pe_chk_1245 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1246 (by omega) (by omega)) else (if h : i < 100079 then checkRangeFast_sound ch2B_pe_chk_1247 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1248 (by omega) (by omega))) else (if h : i < 100250 then (if h : i < 100195 then checkRangeFast_sound ch2B_pe_chk_1249 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1250 (by omega) (by omega)) else (if h : i < 100319 then checkRangeFast_sound ch2B_pe_chk_1251 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1252 (by omega) (by omega))))
                else
                  if h : i < 100787 then
                    (if h : i < 100593 then (if h : i < 100527 then checkRangeFast_sound ch2B_pe_chk_1253 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1254 (by omega) (by omega)) else (if h : i < 100680 then checkRangeFast_sound ch2B_pe_chk_1255 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1256 (by omega) (by omega)))
                  else
                    (if h : i < 100971 then (if h : i < 100888 then checkRangeFast_sound ch2B_pe_chk_1257 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1258 (by omega) (by omega)) else (if h : i < 101081 then checkRangeFast_sound ch2B_pe_chk_1259 (by omega) (by omega) else (if h : i < 101180 then checkRangeFast_sound ch2B_pe_chk_1260 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1261 (by omega) (by omega))))
            else
              if h : i < 102527 then
                if h : i < 101929 then
                  (if h : i < 101608 then (if h : i < 101423 then (if h : i < 101359 then checkRangeFast_sound ch2B_pe_chk_1262 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1263 (by omega) (by omega)) else (if h : i < 101500 then checkRangeFast_sound ch2B_pe_chk_1264 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1265 (by omega) (by omega))) else (if h : i < 101766 then (if h : i < 101705 then checkRangeFast_sound ch2B_pe_chk_1266 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1267 (by omega) (by omega)) else (if h : i < 101846 then checkRangeFast_sound ch2B_pe_chk_1268 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1269 (by omega) (by omega))))
                else
                  if h : i < 102210 then
                    (if h : i < 102079 then (if h : i < 102023 then checkRangeFast_sound ch2B_pe_chk_1270 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1271 (by omega) (by omega)) else (if h : i < 102137 then checkRangeFast_sound ch2B_pe_chk_1272 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1273 (by omega) (by omega)))
                  else
                    (if h : i < 102375 then (if h : i < 102318 then checkRangeFast_sound ch2B_pe_chk_1274 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1275 (by omega) (by omega)) else (if h : i < 102424 then checkRangeFast_sound ch2B_pe_chk_1276 (by omega) (by omega) else (if h : i < 102477 then checkRangeFast_sound ch2B_pe_chk_1277 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1278 (by omega) (by omega))))
              else
                if h : i < 103073 then
                  (if h : i < 102809 then (if h : i < 102714 then (if h : i < 102618 then checkRangeFast_sound ch2B_pe_chk_1279 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1280 (by omega) (by omega)) else (if h : i < 102758 then checkRangeFast_sound ch2B_pe_chk_1281 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1282 (by omega) (by omega))) else (if h : i < 102904 then (if h : i < 102858 then checkRangeFast_sound ch2B_pe_chk_1283 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1284 (by omega) (by omega)) else (if h : i < 102973 then checkRangeFast_sound ch2B_pe_chk_1285 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1286 (by omega) (by omega))))
                else
                  if h : i < 103284 then
                    (if h : i < 103192 then (if h : i < 103163 then checkRangeFast_sound ch2B_pe_chk_1287 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1288 (by omega) (by omega)) else (if h : i < 103242 then checkRangeFast_sound ch2B_pe_chk_1289 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1290 (by omega) (by omega)))
                  else
                    (if h : i < 103391 then (if h : i < 103336 then checkRangeFast_sound ch2B_pe_chk_1291 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1292 (by omega) (by omega)) else (if h : i < 103470 then checkRangeFast_sound ch2B_pe_chk_1293 (by omega) (by omega) else (if h : i < 103566 then checkRangeFast_sound ch2B_pe_chk_1294 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1295 (by omega) (by omega))))
          else
            if h : i < 105564 then
              if h : i < 104611 then
                if h : i < 104096 then
                  (if h : i < 103803 then (if h : i < 103711 then (if h : i < 103669 then checkRangeFast_sound ch2B_pe_chk_1296 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1297 (by omega) (by omega)) else (if h : i < 103753 then checkRangeFast_sound ch2B_pe_chk_1298 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1299 (by omega) (by omega))) else (if h : i < 103930 then (if h : i < 103858 then checkRangeFast_sound ch2B_pe_chk_1300 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1301 (by omega) (by omega)) else (if h : i < 104032 then checkRangeFast_sound ch2B_pe_chk_1302 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1303 (by omega) (by omega))))
                else
                  if h : i < 104280 then
                    (if h : i < 104191 then (if h : i < 104139 then checkRangeFast_sound ch2B_pe_chk_1304 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1305 (by omega) (by omega)) else (if h : i < 104230 then checkRangeFast_sound ch2B_pe_chk_1306 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1307 (by omega) (by omega)))
                  else
                    (if h : i < 104381 then (if h : i < 104325 then checkRangeFast_sound ch2B_pe_chk_1308 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1309 (by omega) (by omega)) else (if h : i < 104448 then checkRangeFast_sound ch2B_pe_chk_1310 (by omega) (by omega) else (if h : i < 104549 then checkRangeFast_sound ch2B_pe_chk_1311 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1312 (by omega) (by omega))))
              else
                if h : i < 105051 then
                  (if h : i < 104800 then (if h : i < 104709 then (if h : i < 104652 then checkRangeFast_sound ch2B_pe_chk_1313 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1314 (by omega) (by omega)) else (if h : i < 104748 then checkRangeFast_sound ch2B_pe_chk_1315 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1316 (by omega) (by omega))) else (if h : i < 104893 then (if h : i < 104850 then checkRangeFast_sound ch2B_pe_chk_1317 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1318 (by omega) (by omega)) else (if h : i < 104950 then checkRangeFast_sound ch2B_pe_chk_1319 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1320 (by omega) (by omega))))
                else
                  if h : i < 105298 then
                    (if h : i < 105212 then (if h : i < 105138 then checkRangeFast_sound ch2B_pe_chk_1321 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1322 (by omega) (by omega)) else (if h : i < 105257 then checkRangeFast_sound ch2B_pe_chk_1323 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1324 (by omega) (by omega)))
                  else
                    (if h : i < 105400 then (if h : i < 105351 then checkRangeFast_sound ch2B_pe_chk_1325 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1326 (by omega) (by omega)) else (if h : i < 105444 then checkRangeFast_sound ch2B_pe_chk_1327 (by omega) (by omega) else (if h : i < 105498 then checkRangeFast_sound ch2B_pe_chk_1328 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1329 (by omega) (by omega))))
            else
              if h : i < 106619 then
                if h : i < 106053 then
                  (if h : i < 105851 then (if h : i < 105741 then (if h : i < 105663 then checkRangeFast_sound ch2B_pe_chk_1330 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1331 (by omega) (by omega)) else (if h : i < 105805 then checkRangeFast_sound ch2B_pe_chk_1332 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1333 (by omega) (by omega))) else (if h : i < 105957 then (if h : i < 105902 then checkRangeFast_sound ch2B_pe_chk_1334 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1335 (by omega) (by omega)) else (if h : i < 106006 then checkRangeFast_sound ch2B_pe_chk_1336 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1337 (by omega) (by omega))))
                else
                  if h : i < 106351 then
                    (if h : i < 106164 then (if h : i < 106112 then checkRangeFast_sound ch2B_pe_chk_1338 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1339 (by omega) (by omega)) else (if h : i < 106267 then checkRangeFast_sound ch2B_pe_chk_1340 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1341 (by omega) (by omega)))
                  else
                    (if h : i < 106461 then (if h : i < 106413 then checkRangeFast_sound ch2B_pe_chk_1342 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1343 (by omega) (by omega)) else (if h : i < 106517 then checkRangeFast_sound ch2B_pe_chk_1344 (by omega) (by omega) else (if h : i < 106575 then checkRangeFast_sound ch2B_pe_chk_1345 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1346 (by omega) (by omega))))
              else
                if h : i < 107222 then
                  if h : i < 106864 then
                    (if h : i < 106716 then (if h : i < 106665 then checkRangeFast_sound ch2B_pe_chk_1347 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1348 (by omega) (by omega)) else (if h : i < 106769 then checkRangeFast_sound ch2B_pe_chk_1349 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1350 (by omega) (by omega)))
                  else
                    (if h : i < 107045 then (if h : i < 106958 then checkRangeFast_sound ch2B_pe_chk_1351 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1352 (by omega) (by omega)) else (if h : i < 107103 then checkRangeFast_sound ch2B_pe_chk_1353 (by omega) (by omega) else (if h : i < 107172 then checkRangeFast_sound ch2B_pe_chk_1354 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1355 (by omega) (by omega))))
                else
                  if h : i < 107436 then
                    (if h : i < 107322 then (if h : i < 107269 then checkRangeFast_sound ch2B_pe_chk_1356 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1357 (by omega) (by omega)) else (if h : i < 107363 then checkRangeFast_sound ch2B_pe_chk_1358 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1359 (by omega) (by omega)))
                  else
                    (if h : i < 107649 then (if h : i < 107544 then checkRangeFast_sound ch2B_pe_chk_1360 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1361 (by omega) (by omega)) else (if h : i < 107715 then checkRangeFast_sound ch2B_pe_chk_1362 (by omega) (by omega) else (if h : i < 107778 then checkRangeFast_sound ch2B_pe_chk_1363 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1364 (by omega) (by omega))))
      else
        if h : i < 118998 then
          if h : i < 112800 then
            if h : i < 109844 then
              if h : i < 108870 then
                if h : i < 108339 then
                  (if h : i < 108011 then (if h : i < 107911 then (if h : i < 107874 then checkRangeFast_sound ch2B_pe_chk_1365 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1366 (by omega) (by omega)) else (if h : i < 107953 then checkRangeFast_sound ch2B_pe_chk_1367 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1368 (by omega) (by omega))) else (if h : i < 108220 then (if h : i < 108094 then checkRangeFast_sound ch2B_pe_chk_1369 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1370 (by omega) (by omega)) else (if h : i < 108293 then checkRangeFast_sound ch2B_pe_chk_1371 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1372 (by omega) (by omega))))
                else
                  if h : i < 108532 then
                    (if h : i < 108429 then (if h : i < 108392 then checkRangeFast_sound ch2B_pe_chk_1373 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1374 (by omega) (by omega)) else (if h : i < 108483 then checkRangeFast_sound ch2B_pe_chk_1375 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1376 (by omega) (by omega)))
                  else
                    (if h : i < 108723 then (if h : i < 108616 then checkRangeFast_sound ch2B_pe_chk_1377 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1378 (by omega) (by omega)) else (if h : i < 108774 then checkRangeFast_sound ch2B_pe_chk_1379 (by omega) (by omega) else (if h : i < 108831 then checkRangeFast_sound ch2B_pe_chk_1380 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1381 (by omega) (by omega))))
              else
                if h : i < 109327 then
                  (if h : i < 109089 then (if h : i < 108959 then (if h : i < 108911 then checkRangeFast_sound ch2B_pe_chk_1382 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1383 (by omega) (by omega)) else (if h : i < 109013 then checkRangeFast_sound ch2B_pe_chk_1384 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1385 (by omega) (by omega))) else (if h : i < 109230 then (if h : i < 109172 then checkRangeFast_sound ch2B_pe_chk_1386 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1387 (by omega) (by omega)) else (if h : i < 109274 then checkRangeFast_sound ch2B_pe_chk_1388 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1389 (by omega) (by omega))))
                else
                  if h : i < 109581 then
                    (if h : i < 109444 then (if h : i < 109378 then checkRangeFast_sound ch2B_pe_chk_1390 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1391 (by omega) (by omega)) else (if h : i < 109518 then checkRangeFast_sound ch2B_pe_chk_1392 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1393 (by omega) (by omega)))
                  else
                    (if h : i < 109677 then (if h : i < 109620 then checkRangeFast_sound ch2B_pe_chk_1394 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1395 (by omega) (by omega)) else (if h : i < 109724 then checkRangeFast_sound ch2B_pe_chk_1396 (by omega) (by omega) else (if h : i < 109771 then checkRangeFast_sound ch2B_pe_chk_1397 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1398 (by omega) (by omega))))
            else
              if h : i < 110850 then
                if h : i < 110310 then
                  (if h : i < 110068 then (if h : i < 109962 then (if h : i < 109918 then checkRangeFast_sound ch2B_pe_chk_1399 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1400 (by omega) (by omega)) else (if h : i < 110029 then checkRangeFast_sound ch2B_pe_chk_1401 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1402 (by omega) (by omega))) else (if h : i < 110205 then (if h : i < 110122 then checkRangeFast_sound ch2B_pe_chk_1403 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1404 (by omega) (by omega)) else (if h : i < 110256 then checkRangeFast_sound ch2B_pe_chk_1405 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1406 (by omega) (by omega))))
                else
                  if h : i < 110551 then
                    (if h : i < 110433 then (if h : i < 110357 then checkRangeFast_sound ch2B_pe_chk_1407 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1408 (by omega) (by omega)) else (if h : i < 110502 then checkRangeFast_sound ch2B_pe_chk_1409 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1410 (by omega) (by omega)))
                  else
                    (if h : i < 110680 then (if h : i < 110605 then checkRangeFast_sound ch2B_pe_chk_1411 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1412 (by omega) (by omega)) else (if h : i < 110726 then checkRangeFast_sound ch2B_pe_chk_1413 (by omega) (by omega) else (if h : i < 110797 then checkRangeFast_sound ch2B_pe_chk_1414 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1415 (by omega) (by omega))))
              else
                if h : i < 111709 then
                  (if h : i < 111171 then (if h : i < 110983 then (if h : i < 110912 then checkRangeFast_sound ch2B_pe_chk_1416 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1417 (by omega) (by omega)) else (if h : i < 111059 then checkRangeFast_sound ch2B_pe_chk_1418 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1419 (by omega) (by omega))) else (if h : i < 111438 then (if h : i < 111283 then checkRangeFast_sound ch2B_pe_chk_1420 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1421 (by omega) (by omega)) else (if h : i < 111578 then checkRangeFast_sound ch2B_pe_chk_1422 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1423 (by omega) (by omega))))
                else
                  if h : i < 112215 then
                    (if h : i < 111982 then (if h : i < 111877 then checkRangeFast_sound ch2B_pe_chk_1424 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1425 (by omega) (by omega)) else (if h : i < 112110 then checkRangeFast_sound ch2B_pe_chk_1426 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1427 (by omega) (by omega)))
                  else
                    (if h : i < 112455 then (if h : i < 112361 then checkRangeFast_sound ch2B_pe_chk_1428 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1429 (by omega) (by omega)) else (if h : i < 112587 then checkRangeFast_sound ch2B_pe_chk_1430 (by omega) (by omega) else (if h : i < 112707 then checkRangeFast_sound ch2B_pe_chk_1431 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1432 (by omega) (by omega))))
          else
            if h : i < 116108 then
              if h : i < 114543 then
                if h : i < 113661 then
                  (if h : i < 113235 then (if h : i < 113045 then (if h : i < 112934 then checkRangeFast_sound ch2B_pe_chk_1433 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1434 (by omega) (by omega)) else (if h : i < 113124 then checkRangeFast_sound ch2B_pe_chk_1435 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1436 (by omega) (by omega))) else (if h : i < 113469 then (if h : i < 113392 then checkRangeFast_sound ch2B_pe_chk_1437 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1438 (by omega) (by omega)) else (if h : i < 113563 then checkRangeFast_sound ch2B_pe_chk_1439 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1440 (by omega) (by omega))))
                else
                  if h : i < 114059 then
                    (if h : i < 113879 then (if h : i < 113803 then checkRangeFast_sound ch2B_pe_chk_1441 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1442 (by omega) (by omega)) else (if h : i < 113965 then checkRangeFast_sound ch2B_pe_chk_1443 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1444 (by omega) (by omega)))
                  else
                    (if h : i < 114306 then (if h : i < 114228 then checkRangeFast_sound ch2B_pe_chk_1445 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1446 (by omega) (by omega)) else (if h : i < 114379 then checkRangeFast_sound ch2B_pe_chk_1447 (by omega) (by omega) else (if h : i < 114459 then checkRangeFast_sound ch2B_pe_chk_1448 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1449 (by omega) (by omega))))
              else
                if h : i < 115365 then
                  (if h : i < 114952 then (if h : i < 114785 then (if h : i < 114703 then checkRangeFast_sound ch2B_pe_chk_1450 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1451 (by omega) (by omega)) else (if h : i < 114864 then checkRangeFast_sound ch2B_pe_chk_1452 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1453 (by omega) (by omega))) else (if h : i < 115150 then (if h : i < 115030 then checkRangeFast_sound ch2B_pe_chk_1454 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1455 (by omega) (by omega)) else (if h : i < 115290 then checkRangeFast_sound ch2B_pe_chk_1456 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1457 (by omega) (by omega))))
                else
                  if h : i < 115716 then
                    (if h : i < 115515 then (if h : i < 115455 then checkRangeFast_sound ch2B_pe_chk_1458 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1459 (by omega) (by omega)) else (if h : i < 115589 then checkRangeFast_sound ch2B_pe_chk_1460 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1461 (by omega) (by omega)))
                  else
                    (if h : i < 115895 then (if h : i < 115815 then checkRangeFast_sound ch2B_pe_chk_1462 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1463 (by omega) (by omega)) else (if h : i < 115973 then checkRangeFast_sound ch2B_pe_chk_1464 (by omega) (by omega) else (if h : i < 116039 then checkRangeFast_sound ch2B_pe_chk_1465 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1466 (by omega) (by omega))))
            else
              if h : i < 117712 then
                if h : i < 116836 then
                  (if h : i < 116521 then (if h : i < 116346 then (if h : i < 116201 then checkRangeFast_sound ch2B_pe_chk_1467 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1468 (by omega) (by omega)) else (if h : i < 116441 then checkRangeFast_sound ch2B_pe_chk_1469 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1470 (by omega) (by omega))) else (if h : i < 116670 then (if h : i < 116604 then checkRangeFast_sound ch2B_pe_chk_1471 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1472 (by omega) (by omega)) else (if h : i < 116751 then checkRangeFast_sound ch2B_pe_chk_1473 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1474 (by omega) (by omega))))
                else
                  if h : i < 117236 then
                    (if h : i < 117061 then (if h : i < 116985 then checkRangeFast_sound ch2B_pe_chk_1475 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1476 (by omega) (by omega)) else (if h : i < 117162 then checkRangeFast_sound ch2B_pe_chk_1477 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1478 (by omega) (by omega)))
                  else
                    (if h : i < 117365 then (if h : i < 117297 then checkRangeFast_sound ch2B_pe_chk_1479 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1480 (by omega) (by omega)) else (if h : i < 117520 then checkRangeFast_sound ch2B_pe_chk_1481 (by omega) (by omega) else (if h : i < 117638 then checkRangeFast_sound ch2B_pe_chk_1482 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1483 (by omega) (by omega))))
              else
                if h : i < 118340 then
                  (if h : i < 118049 then (if h : i < 117830 then (if h : i < 117781 then checkRangeFast_sound ch2B_pe_chk_1484 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1485 (by omega) (by omega)) else (if h : i < 117902 then checkRangeFast_sound ch2B_pe_chk_1486 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1487 (by omega) (by omega))) else (if h : i < 118225 then (if h : i < 118158 then checkRangeFast_sound ch2B_pe_chk_1488 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1489 (by omega) (by omega)) else (if h : i < 118274 then checkRangeFast_sound ch2B_pe_chk_1490 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1491 (by omega) (by omega))))
                else
                  if h : i < 118662 then
                    (if h : i < 118548 then (if h : i < 118427 then checkRangeFast_sound ch2B_pe_chk_1492 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1493 (by omega) (by omega)) else (if h : i < 118618 then checkRangeFast_sound ch2B_pe_chk_1494 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1495 (by omega) (by omega)))
                  else
                    (if h : i < 118764 then (if h : i < 118715 then checkRangeFast_sound ch2B_pe_chk_1496 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1497 (by omega) (by omega)) else (if h : i < 118860 then checkRangeFast_sound ch2B_pe_chk_1498 (by omega) (by omega) else (if h : i < 118945 then checkRangeFast_sound ch2B_pe_chk_1499 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1500 (by omega) (by omega))))
        else
          if h : i < 123098 then
            if h : i < 121306 then
              if h : i < 120126 then
                if h : i < 119496 then
                  (if h : i < 119272 then (if h : i < 119102 then (if h : i < 119048 then checkRangeFast_sound ch2B_pe_chk_1501 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1502 (by omega) (by omega)) else (if h : i < 119179 then checkRangeFast_sound ch2B_pe_chk_1503 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1504 (by omega) (by omega))) else (if h : i < 119376 then (if h : i < 119327 then checkRangeFast_sound ch2B_pe_chk_1505 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1506 (by omega) (by omega)) else (if h : i < 119429 then checkRangeFast_sound ch2B_pe_chk_1507 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1508 (by omega) (by omega))))
                else
                  if h : i < 119763 then
                    (if h : i < 119639 then (if h : i < 119585 then checkRangeFast_sound ch2B_pe_chk_1509 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1510 (by omega) (by omega)) else (if h : i < 119700 then checkRangeFast_sound ch2B_pe_chk_1511 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1512 (by omega) (by omega)))
                  else
                    (if h : i < 119912 then (if h : i < 119846 then checkRangeFast_sound ch2B_pe_chk_1513 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1514 (by omega) (by omega)) else (if h : i < 119977 then checkRangeFast_sound ch2B_pe_chk_1515 (by omega) (by omega) else (if h : i < 120039 then checkRangeFast_sound ch2B_pe_chk_1516 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1517 (by omega) (by omega))))
              else
                if h : i < 120769 then
                  (if h : i < 120426 then (if h : i < 120271 then (if h : i < 120192 then checkRangeFast_sound ch2B_pe_chk_1518 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1519 (by omega) (by omega)) else (if h : i < 120345 then checkRangeFast_sound ch2B_pe_chk_1520 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1521 (by omega) (by omega))) else (if h : i < 120581 then (if h : i < 120501 then checkRangeFast_sound ch2B_pe_chk_1522 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1523 (by omega) (by omega)) else (if h : i < 120670 then checkRangeFast_sound ch2B_pe_chk_1524 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1525 (by omega) (by omega))))
                else
                  if h : i < 121044 then
                    (if h : i < 120913 then (if h : i < 120856 then checkRangeFast_sound ch2B_pe_chk_1526 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1527 (by omega) (by omega)) else (if h : i < 120979 then checkRangeFast_sound ch2B_pe_chk_1528 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1529 (by omega) (by omega)))
                  else
                    (if h : i < 121134 then (if h : i < 121076 then checkRangeFast_sound ch2B_pe_chk_1530 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1531 (by omega) (by omega)) else (if h : i < 121214 then checkRangeFast_sound ch2B_pe_chk_1532 (by omega) (by omega) else (if h : i < 121247 then checkRangeFast_sound ch2B_pe_chk_1533 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1534 (by omega) (by omega))))
            else
              if h : i < 122251 then
                if h : i < 121786 then
                  (if h : i < 121551 then (if h : i < 121407 then (if h : i < 121381 then checkRangeFast_sound ch2B_pe_chk_1535 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1536 (by omega) (by omega)) else (if h : i < 121466 then checkRangeFast_sound ch2B_pe_chk_1537 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1538 (by omega) (by omega))) else (if h : i < 121639 then (if h : i < 121602 then checkRangeFast_sound ch2B_pe_chk_1539 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1540 (by omega) (by omega)) else (if h : i < 121698 then checkRangeFast_sound ch2B_pe_chk_1541 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1542 (by omega) (by omega))))
                else
                  if h : i < 121984 then
                    (if h : i < 121885 then (if h : i < 121858 then checkRangeFast_sound ch2B_pe_chk_1543 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1544 (by omega) (by omega)) else (if h : i < 121930 then checkRangeFast_sound ch2B_pe_chk_1545 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1546 (by omega) (by omega)))
                  else
                    (if h : i < 122139 then (if h : i < 122064 then checkRangeFast_sound ch2B_pe_chk_1547 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1548 (by omega) (by omega)) else (if h : i < 122173 then checkRangeFast_sound ch2B_pe_chk_1549 (by omega) (by omega) else (if h : i < 122206 then checkRangeFast_sound ch2B_pe_chk_1550 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1551 (by omega) (by omega))))
              else
                if h : i < 122662 then
                  (if h : i < 122515 then (if h : i < 122343 then (if h : i < 122295 then checkRangeFast_sound ch2B_pe_chk_1552 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1553 (by omega) (by omega)) else (if h : i < 122436 then checkRangeFast_sound ch2B_pe_chk_1554 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1555 (by omega) (by omega))) else (if h : i < 122584 then (if h : i < 122543 then checkRangeFast_sound ch2B_pe_chk_1556 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1557 (by omega) (by omega)) else (if h : i < 122623 then checkRangeFast_sound ch2B_pe_chk_1558 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1559 (by omega) (by omega))))
                else
                  if h : i < 122907 then
                    (if h : i < 122787 then (if h : i < 122710 then checkRangeFast_sound ch2B_pe_chk_1560 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1561 (by omega) (by omega)) else (if h : i < 122877 then checkRangeFast_sound ch2B_pe_chk_1562 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1563 (by omega) (by omega)))
                  else
                    (if h : i < 122982 then (if h : i < 122942 then checkRangeFast_sound ch2B_pe_chk_1564 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1565 (by omega) (by omega)) else (if h : i < 123011 then checkRangeFast_sound ch2B_pe_chk_1566 (by omega) (by omega) else (if h : i < 123047 then checkRangeFast_sound ch2B_pe_chk_1567 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1568 (by omega) (by omega))))
          else
            if h : i < 124809 then
              if h : i < 123928 then
                if h : i < 123485 then
                  (if h : i < 123332 then (if h : i < 123236 then (if h : i < 123151 then checkRangeFast_sound ch2B_pe_chk_1569 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1570 (by omega) (by omega)) else (if h : i < 123306 then checkRangeFast_sound ch2B_pe_chk_1571 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1572 (by omega) (by omega))) else (if h : i < 123411 then (if h : i < 123376 then checkRangeFast_sound ch2B_pe_chk_1573 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1574 (by omega) (by omega)) else (if h : i < 123447 then checkRangeFast_sound ch2B_pe_chk_1575 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1576 (by omega) (by omega))))
                else
                  if h : i < 123734 then
                    (if h : i < 123581 then (if h : i < 123534 then checkRangeFast_sound ch2B_pe_chk_1577 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1578 (by omega) (by omega)) else (if h : i < 123658 then checkRangeFast_sound ch2B_pe_chk_1579 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1580 (by omega) (by omega)))
                  else
                    (if h : i < 123809 then (if h : i < 123773 then checkRangeFast_sound ch2B_pe_chk_1581 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1582 (by omega) (by omega)) else (if h : i < 123852 then checkRangeFast_sound ch2B_pe_chk_1583 (by omega) (by omega) else (if h : i < 123890 then checkRangeFast_sound ch2B_pe_chk_1584 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1585 (by omega) (by omega))))
              else
                if h : i < 124350 then
                  (if h : i < 124150 then (if h : i < 124017 then (if h : i < 123975 then checkRangeFast_sound ch2B_pe_chk_1586 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1587 (by omega) (by omega)) else (if h : i < 124072 then checkRangeFast_sound ch2B_pe_chk_1588 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1589 (by omega) (by omega))) else (if h : i < 124276 then (if h : i < 124229 then checkRangeFast_sound ch2B_pe_chk_1590 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1591 (by omega) (by omega)) else (if h : i < 124312 then checkRangeFast_sound ch2B_pe_chk_1592 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1593 (by omega) (by omega))))
                else
                  if h : i < 124513 then
                    (if h : i < 124426 then (if h : i < 124388 then checkRangeFast_sound ch2B_pe_chk_1594 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1595 (by omega) (by omega)) else (if h : i < 124474 then checkRangeFast_sound ch2B_pe_chk_1596 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1597 (by omega) (by omega)))
                  else
                    (if h : i < 124606 then (if h : i < 124556 then checkRangeFast_sound ch2B_pe_chk_1598 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1599 (by omega) (by omega)) else (if h : i < 124678 then checkRangeFast_sound ch2B_pe_chk_1600 (by omega) (by omega) else (if h : i < 124762 then checkRangeFast_sound ch2B_pe_chk_1601 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1602 (by omega) (by omega))))
            else
              if h : i < 125638 then
                if h : i < 125175 then
                  (if h : i < 124997 then (if h : i < 124904 then (if h : i < 124870 then checkRangeFast_sound ch2B_pe_chk_1603 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1604 (by omega) (by omega)) else (if h : i < 124943 then checkRangeFast_sound ch2B_pe_chk_1605 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1606 (by omega) (by omega))) else (if h : i < 125082 then (if h : i < 125040 then checkRangeFast_sound ch2B_pe_chk_1607 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1608 (by omega) (by omega)) else (if h : i < 125126 then checkRangeFast_sound ch2B_pe_chk_1609 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1610 (by omega) (by omega))))
                else
                  if h : i < 125421 then
                    (if h : i < 125319 then (if h : i < 125241 then checkRangeFast_sound ch2B_pe_chk_1611 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1612 (by omega) (by omega)) else (if h : i < 125379 then checkRangeFast_sound ch2B_pe_chk_1613 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1614 (by omega) (by omega)))
                  else
                    (if h : i < 125495 then (if h : i < 125457 then checkRangeFast_sound ch2B_pe_chk_1615 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1616 (by omega) (by omega)) else (if h : i < 125547 then checkRangeFast_sound ch2B_pe_chk_1617 (by omega) (by omega) else (if h : i < 125592 then checkRangeFast_sound ch2B_pe_chk_1618 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1619 (by omega) (by omega))))
              else
                if h : i < 126093 then
                  if h : i < 125823 then
                    (if h : i < 125715 then (if h : i < 125672 then checkRangeFast_sound ch2B_pe_chk_1620 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1621 (by omega) (by omega)) else (if h : i < 125761 then checkRangeFast_sound ch2B_pe_chk_1622 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1623 (by omega) (by omega)))
                  else
                    (if h : i < 125943 then (if h : i < 125896 then checkRangeFast_sound ch2B_pe_chk_1624 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1625 (by omega) (by omega)) else (if h : i < 125993 then checkRangeFast_sound ch2B_pe_chk_1626 (by omega) (by omega) else (if h : i < 126037 then checkRangeFast_sound ch2B_pe_chk_1627 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1628 (by omega) (by omega))))
                else
                  if h : i < 126261 then
                    (if h : i < 126186 then (if h : i < 126138 then checkRangeFast_sound ch2B_pe_chk_1629 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1630 (by omega) (by omega)) else (if h : i < 126223 then checkRangeFast_sound ch2B_pe_chk_1631 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1632 (by omega) (by omega)))
                  else
                    (if h : i < 126359 then (if h : i < 126300 then checkRangeFast_sound ch2B_pe_chk_1633 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1634 (by omega) (by omega)) else (if h : i < 126434 then checkRangeFast_sound ch2B_pe_chk_1635 (by omega) (by omega) else (if h : i < 126504 then checkRangeFast_sound ch2B_pe_chk_1636 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1637 (by omega) (by omega))))

private theorem ch2B_pe_all_3 : ∀ i, 126558 ≤ i → i < 176857 → (checkPEdgeByVStepAt ch2B_Mv ch2B_pools ch2B_vStep ch2B_peByP1) i = true := fun i hlo hi =>
      if h : i < 144514 then
        if h : i < 134218 then
          if h : i < 129865 then
            if h : i < 128312 then
              if h : i < 127420 then
                if h : i < 126933 then
                  (if h : i < 126755 then (if h : i < 126659 then (if h : i < 126602 then checkRangeFast_sound ch2B_pe_chk_1638 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1639 (by omega) (by omega)) else (if h : i < 126711 then checkRangeFast_sound ch2B_pe_chk_1640 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1641 (by omega) (by omega))) else (if h : i < 126831 then (if h : i < 126793 then checkRangeFast_sound ch2B_pe_chk_1642 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1643 (by omega) (by omega)) else (if h : i < 126879 then checkRangeFast_sound ch2B_pe_chk_1644 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1645 (by omega) (by omega))))
                else
                  if h : i < 127205 then
                    (if h : i < 127075 then (if h : i < 127009 then checkRangeFast_sound ch2B_pe_chk_1646 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1647 (by omega) (by omega)) else (if h : i < 127150 then checkRangeFast_sound ch2B_pe_chk_1648 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1649 (by omega) (by omega)))
                  else
                    (if h : i < 127293 then (if h : i < 127251 then checkRangeFast_sound ch2B_pe_chk_1650 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1651 (by omega) (by omega)) else (if h : i < 127330 then checkRangeFast_sound ch2B_pe_chk_1652 (by omega) (by omega) else (if h : i < 127375 then checkRangeFast_sound ch2B_pe_chk_1653 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1654 (by omega) (by omega))))
              else
                if h : i < 127857 then
                  (if h : i < 127685 then (if h : i < 127554 then (if h : i < 127479 then checkRangeFast_sound ch2B_pe_chk_1655 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1656 (by omega) (by omega)) else (if h : i < 127632 then checkRangeFast_sound ch2B_pe_chk_1657 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1658 (by omega) (by omega))) else (if h : i < 127768 then (if h : i < 127725 then checkRangeFast_sound ch2B_pe_chk_1659 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1660 (by omega) (by omega)) else (if h : i < 127814 then checkRangeFast_sound ch2B_pe_chk_1661 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1662 (by omega) (by omega))))
                else
                  if h : i < 128099 then
                    (if h : i < 127963 then (if h : i < 127907 then checkRangeFast_sound ch2B_pe_chk_1663 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1664 (by omega) (by omega)) else (if h : i < 128044 then checkRangeFast_sound ch2B_pe_chk_1665 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1666 (by omega) (by omega)))
                  else
                    (if h : i < 128192 then (if h : i < 128143 then checkRangeFast_sound ch2B_pe_chk_1667 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1668 (by omega) (by omega)) else (if h : i < 128231 then checkRangeFast_sound ch2B_pe_chk_1669 (by omega) (by omega) else (if h : i < 128271 then checkRangeFast_sound ch2B_pe_chk_1670 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1671 (by omega) (by omega))))
            else
              if h : i < 129103 then
                if h : i < 128700 then
                  (if h : i < 128525 then (if h : i < 128415 then (if h : i < 128357 then checkRangeFast_sound ch2B_pe_chk_1672 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1673 (by omega) (by omega)) else (if h : i < 128482 then checkRangeFast_sound ch2B_pe_chk_1674 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1675 (by omega) (by omega))) else (if h : i < 128621 then (if h : i < 128571 then checkRangeFast_sound ch2B_pe_chk_1676 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1677 (by omega) (by omega)) else (if h : i < 128658 then checkRangeFast_sound ch2B_pe_chk_1678 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1679 (by omega) (by omega))))
                else
                  if h : i < 128887 then
                    (if h : i < 128783 then (if h : i < 128738 then checkRangeFast_sound ch2B_pe_chk_1680 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1681 (by omega) (by omega)) else (if h : i < 128836 then checkRangeFast_sound ch2B_pe_chk_1682 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1683 (by omega) (by omega)))
                  else
                    (if h : i < 128979 then (if h : i < 128935 then checkRangeFast_sound ch2B_pe_chk_1684 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1685 (by omega) (by omega)) else (if h : i < 129018 then checkRangeFast_sound ch2B_pe_chk_1686 (by omega) (by omega) else (if h : i < 129056 then checkRangeFast_sound ch2B_pe_chk_1687 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1688 (by omega) (by omega))))
              else
                if h : i < 129463 then
                  (if h : i < 129284 then (if h : i < 129203 then (if h : i < 129148 then checkRangeFast_sound ch2B_pe_chk_1689 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1690 (by omega) (by omega)) else (if h : i < 129242 then checkRangeFast_sound ch2B_pe_chk_1691 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1692 (by omega) (by omega))) else (if h : i < 129366 then (if h : i < 129316 then checkRangeFast_sound ch2B_pe_chk_1693 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1694 (by omega) (by omega)) else (if h : i < 129423 then checkRangeFast_sound ch2B_pe_chk_1695 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1696 (by omega) (by omega))))
                else
                  if h : i < 129647 then
                    (if h : i < 129531 then (if h : i < 129497 then checkRangeFast_sound ch2B_pe_chk_1697 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1698 (by omega) (by omega)) else (if h : i < 129599 then checkRangeFast_sound ch2B_pe_chk_1699 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1700 (by omega) (by omega)))
                  else
                    (if h : i < 129725 then (if h : i < 129684 then checkRangeFast_sound ch2B_pe_chk_1701 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1702 (by omega) (by omega)) else (if h : i < 129780 then checkRangeFast_sound ch2B_pe_chk_1703 (by omega) (by omega) else (if h : i < 129822 then checkRangeFast_sound ch2B_pe_chk_1704 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1705 (by omega) (by omega))))
          else
            if h : i < 132373 then
              if h : i < 131271 then
                if h : i < 130387 then
                  (if h : i < 130058 then (if h : i < 129961 then (if h : i < 129920 then checkRangeFast_sound ch2B_pe_chk_1706 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1707 (by omega) (by omega)) else (if h : i < 130006 then checkRangeFast_sound ch2B_pe_chk_1708 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1709 (by omega) (by omega))) else (if h : i < 130184 then (if h : i < 130116 then checkRangeFast_sound ch2B_pe_chk_1710 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1711 (by omega) (by omega)) else (if h : i < 130302 then checkRangeFast_sound ch2B_pe_chk_1712 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1713 (by omega) (by omega))))
                else
                  if h : i < 130846 then
                    (if h : i < 130589 then (if h : i < 130496 then checkRangeFast_sound ch2B_pe_chk_1714 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1715 (by omega) (by omega)) else (if h : i < 130692 then checkRangeFast_sound ch2B_pe_chk_1716 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1717 (by omega) (by omega)))
                  else
                    (if h : i < 131031 then (if h : i < 130926 then checkRangeFast_sound ch2B_pe_chk_1718 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1719 (by omega) (by omega)) else (if h : i < 131119 then checkRangeFast_sound ch2B_pe_chk_1720 (by omega) (by omega) else (if h : i < 131213 then checkRangeFast_sound ch2B_pe_chk_1721 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1722 (by omega) (by omega))))
              else
                if h : i < 131834 then
                  (if h : i < 131553 then (if h : i < 131411 then (if h : i < 131355 then checkRangeFast_sound ch2B_pe_chk_1723 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1724 (by omega) (by omega)) else (if h : i < 131464 then checkRangeFast_sound ch2B_pe_chk_1725 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1726 (by omega) (by omega))) else (if h : i < 131661 then (if h : i < 131615 then checkRangeFast_sound ch2B_pe_chk_1727 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1728 (by omega) (by omega)) else (if h : i < 131727 then checkRangeFast_sound ch2B_pe_chk_1729 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1730 (by omega) (by omega))))
                else
                  if h : i < 132091 then
                    (if h : i < 131926 then (if h : i < 131870 then checkRangeFast_sound ch2B_pe_chk_1731 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1732 (by omega) (by omega)) else (if h : i < 132014 then checkRangeFast_sound ch2B_pe_chk_1733 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1734 (by omega) (by omega)))
                  else
                    (if h : i < 132193 then (if h : i < 132141 then checkRangeFast_sound ch2B_pe_chk_1735 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1736 (by omega) (by omega)) else (if h : i < 132285 then checkRangeFast_sound ch2B_pe_chk_1737 (by omega) (by omega) else (if h : i < 132328 then checkRangeFast_sound ch2B_pe_chk_1738 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1739 (by omega) (by omega))))
            else
              if h : i < 133277 then
                if h : i < 132786 then
                  (if h : i < 132587 then (if h : i < 132494 then (if h : i < 132422 then checkRangeFast_sound ch2B_pe_chk_1740 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1741 (by omega) (by omega)) else (if h : i < 132543 then checkRangeFast_sound ch2B_pe_chk_1742 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1743 (by omega) (by omega))) else (if h : i < 132704 then (if h : i < 132635 then checkRangeFast_sound ch2B_pe_chk_1744 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1745 (by omega) (by omega)) else (if h : i < 132743 then checkRangeFast_sound ch2B_pe_chk_1746 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1747 (by omega) (by omega))))
                else
                  if h : i < 133018 then
                    (if h : i < 132894 then (if h : i < 132834 then checkRangeFast_sound ch2B_pe_chk_1748 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1749 (by omega) (by omega)) else (if h : i < 132961 then checkRangeFast_sound ch2B_pe_chk_1750 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1751 (by omega) (by omega)))
                  else
                    (if h : i < 133103 then (if h : i < 133059 then checkRangeFast_sound ch2B_pe_chk_1752 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1753 (by omega) (by omega)) else (if h : i < 133184 then checkRangeFast_sound ch2B_pe_chk_1754 (by omega) (by omega) else (if h : i < 133237 then checkRangeFast_sound ch2B_pe_chk_1755 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1756 (by omega) (by omega))))
              else
                if h : i < 133769 then
                  (if h : i < 133505 then (if h : i < 133419 then (if h : i < 133325 then checkRangeFast_sound ch2B_pe_chk_1757 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1758 (by omega) (by omega)) else (if h : i < 133463 then checkRangeFast_sound ch2B_pe_chk_1759 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1760 (by omega) (by omega))) else (if h : i < 133647 then (if h : i < 133588 then checkRangeFast_sound ch2B_pe_chk_1761 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1762 (by omega) (by omega)) else (if h : i < 133698 then checkRangeFast_sound ch2B_pe_chk_1763 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1764 (by omega) (by omega))))
                else
                  if h : i < 133977 then
                    (if h : i < 133876 then (if h : i < 133819 then checkRangeFast_sound ch2B_pe_chk_1765 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1766 (by omega) (by omega)) else (if h : i < 133922 then checkRangeFast_sound ch2B_pe_chk_1767 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1768 (by omega) (by omega)))
                  else
                    (if h : i < 134074 then (if h : i < 134022 then checkRangeFast_sound ch2B_pe_chk_1769 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1770 (by omega) (by omega)) else (if h : i < 134119 then checkRangeFast_sound ch2B_pe_chk_1771 (by omega) (by omega) else (if h : i < 134169 then checkRangeFast_sound ch2B_pe_chk_1772 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1773 (by omega) (by omega))))
        else
          if h : i < 139697 then
            if h : i < 137139 then
              if h : i < 135784 then
                if h : i < 134906 then
                  (if h : i < 134441 then (if h : i < 134295 then (if h : i < 134261 then checkRangeFast_sound ch2B_pe_chk_1774 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1775 (by omega) (by omega)) else (if h : i < 134336 then checkRangeFast_sound ch2B_pe_chk_1776 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1777 (by omega) (by omega))) else (if h : i < 134706 then (if h : i < 134574 then checkRangeFast_sound ch2B_pe_chk_1778 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1779 (by omega) (by omega)) else (if h : i < 134826 then checkRangeFast_sound ch2B_pe_chk_1780 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1781 (by omega) (by omega))))
                else
                  if h : i < 135344 then
                    (if h : i < 135136 then (if h : i < 135066 then checkRangeFast_sound ch2B_pe_chk_1782 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1783 (by omega) (by omega)) else (if h : i < 135276 then checkRangeFast_sound ch2B_pe_chk_1784 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1785 (by omega) (by omega)))
                  else
                    (if h : i < 135560 then (if h : i < 135434 then checkRangeFast_sound ch2B_pe_chk_1786 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1787 (by omega) (by omega)) else (if h : i < 135638 then checkRangeFast_sound ch2B_pe_chk_1788 (by omega) (by omega) else (if h : i < 135705 then checkRangeFast_sound ch2B_pe_chk_1789 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1790 (by omega) (by omega))))
              else
                if h : i < 136480 then
                  (if h : i < 136137 then (if h : i < 136005 then (if h : i < 135908 then checkRangeFast_sound ch2B_pe_chk_1791 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1792 (by omega) (by omega)) else (if h : i < 136070 then checkRangeFast_sound ch2B_pe_chk_1793 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1794 (by omega) (by omega))) else (if h : i < 136336 then (if h : i < 136220 then checkRangeFast_sound ch2B_pe_chk_1795 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1796 (by omega) (by omega)) else (if h : i < 136421 then checkRangeFast_sound ch2B_pe_chk_1797 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1798 (by omega) (by omega))))
                else
                  if h : i < 136833 then
                    (if h : i < 136611 then (if h : i < 136540 then checkRangeFast_sound ch2B_pe_chk_1799 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1800 (by omega) (by omega)) else (if h : i < 136699 then checkRangeFast_sound ch2B_pe_chk_1801 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1802 (by omega) (by omega)))
                  else
                    (if h : i < 136944 then (if h : i < 136880 then checkRangeFast_sound ch2B_pe_chk_1803 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1804 (by omega) (by omega)) else (if h : i < 137008 then checkRangeFast_sound ch2B_pe_chk_1805 (by omega) (by omega) else (if h : i < 137076 then checkRangeFast_sound ch2B_pe_chk_1806 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1807 (by omega) (by omega))))
            else
              if h : i < 138447 then
                if h : i < 137757 then
                  (if h : i < 137444 then (if h : i < 137338 then (if h : i < 137266 then checkRangeFast_sound ch2B_pe_chk_1808 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1809 (by omega) (by omega)) else (if h : i < 137382 then checkRangeFast_sound ch2B_pe_chk_1810 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1811 (by omega) (by omega))) else (if h : i < 137572 then (if h : i < 137512 then checkRangeFast_sound ch2B_pe_chk_1812 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1813 (by omega) (by omega)) else (if h : i < 137648 then checkRangeFast_sound ch2B_pe_chk_1814 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1815 (by omega) (by omega))))
                else
                  if h : i < 138025 then
                    (if h : i < 137898 then (if h : i < 137848 then checkRangeFast_sound ch2B_pe_chk_1816 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1817 (by omega) (by omega)) else (if h : i < 137962 then checkRangeFast_sound ch2B_pe_chk_1818 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1819 (by omega) (by omega)))
                  else
                    (if h : i < 138160 then (if h : i < 138092 then checkRangeFast_sound ch2B_pe_chk_1820 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1821 (by omega) (by omega)) else (if h : i < 138243 then checkRangeFast_sound ch2B_pe_chk_1822 (by omega) (by omega) else (if h : i < 138346 then checkRangeFast_sound ch2B_pe_chk_1823 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1824 (by omega) (by omega))))
              else
                if h : i < 139055 then
                  (if h : i < 138718 then (if h : i < 138592 then (if h : i < 138519 then checkRangeFast_sound ch2B_pe_chk_1825 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1826 (by omega) (by omega)) else (if h : i < 138656 then checkRangeFast_sound ch2B_pe_chk_1827 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1828 (by omega) (by omega))) else (if h : i < 138854 then (if h : i < 138780 then checkRangeFast_sound ch2B_pe_chk_1829 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1830 (by omega) (by omega)) else (if h : i < 138977 then checkRangeFast_sound ch2B_pe_chk_1831 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1832 (by omega) (by omega))))
                else
                  if h : i < 139312 then
                    (if h : i < 139192 then (if h : i < 139120 then checkRangeFast_sound ch2B_pe_chk_1833 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1834 (by omega) (by omega)) else (if h : i < 139253 then checkRangeFast_sound ch2B_pe_chk_1835 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1836 (by omega) (by omega)))
                  else
                    (if h : i < 139429 then (if h : i < 139375 then checkRangeFast_sound ch2B_pe_chk_1837 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1838 (by omega) (by omega)) else (if h : i < 139547 then checkRangeFast_sound ch2B_pe_chk_1839 (by omega) (by omega) else (if h : i < 139618 then checkRangeFast_sound ch2B_pe_chk_1840 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1841 (by omega) (by omega))))
          else
            if h : i < 142218 then
              if h : i < 141024 then
                if h : i < 140309 then
                  (if h : i < 139962 then (if h : i < 139847 then (if h : i < 139779 then checkRangeFast_sound ch2B_pe_chk_1842 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1843 (by omega) (by omega)) else (if h : i < 139908 then checkRangeFast_sound ch2B_pe_chk_1844 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1845 (by omega) (by omega))) else (if h : i < 140090 then (if h : i < 140018 then checkRangeFast_sound ch2B_pe_chk_1846 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1847 (by omega) (by omega)) else (if h : i < 140211 then checkRangeFast_sound ch2B_pe_chk_1848 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1849 (by omega) (by omega))))
                else
                  if h : i < 140588 then
                    (if h : i < 140472 then (if h : i < 140399 then checkRangeFast_sound ch2B_pe_chk_1850 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1851 (by omega) (by omega)) else (if h : i < 140529 then checkRangeFast_sound ch2B_pe_chk_1852 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1853 (by omega) (by omega)))
                  else
                    (if h : i < 140711 then (if h : i < 140636 then checkRangeFast_sound ch2B_pe_chk_1854 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1855 (by omega) (by omega)) else (if h : i < 140831 then checkRangeFast_sound ch2B_pe_chk_1856 (by omega) (by omega) else (if h : i < 140926 then checkRangeFast_sound ch2B_pe_chk_1857 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1858 (by omega) (by omega))))
              else
                if h : i < 141623 then
                  (if h : i < 141259 then (if h : i < 141151 then (if h : i < 141100 then checkRangeFast_sound ch2B_pe_chk_1859 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1860 (by omega) (by omega)) else (if h : i < 141201 then checkRangeFast_sound ch2B_pe_chk_1861 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1862 (by omega) (by omega))) else (if h : i < 141442 then (if h : i < 141342 then checkRangeFast_sound ch2B_pe_chk_1863 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1864 (by omega) (by omega)) else (if h : i < 141557 then checkRangeFast_sound ch2B_pe_chk_1865 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1866 (by omega) (by omega))))
                else
                  if h : i < 141873 then
                    (if h : i < 141729 then (if h : i < 141681 then checkRangeFast_sound ch2B_pe_chk_1867 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1868 (by omega) (by omega)) else (if h : i < 141793 then checkRangeFast_sound ch2B_pe_chk_1869 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1870 (by omega) (by omega)))
                  else
                    (if h : i < 142039 then (if h : i < 141944 then checkRangeFast_sound ch2B_pe_chk_1871 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1872 (by omega) (by omega)) else (if h : i < 142103 then checkRangeFast_sound ch2B_pe_chk_1873 (by omega) (by omega) else (if h : i < 142159 then checkRangeFast_sound ch2B_pe_chk_1874 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1875 (by omega) (by omega))))
            else
              if h : i < 143338 then
                if h : i < 142766 then
                  (if h : i < 142515 then (if h : i < 142350 then (if h : i < 142284 then checkRangeFast_sound ch2B_pe_chk_1876 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1877 (by omega) (by omega)) else (if h : i < 142416 then checkRangeFast_sound ch2B_pe_chk_1878 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1879 (by omega) (by omega))) else (if h : i < 142640 then (if h : i < 142589 then checkRangeFast_sound ch2B_pe_chk_1880 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1881 (by omega) (by omega)) else (if h : i < 142706 then checkRangeFast_sound ch2B_pe_chk_1882 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1883 (by omega) (by omega))))
                else
                  if h : i < 143027 then
                    (if h : i < 142892 then (if h : i < 142824 then checkRangeFast_sound ch2B_pe_chk_1884 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1885 (by omega) (by omega)) else (if h : i < 142968 then checkRangeFast_sound ch2B_pe_chk_1886 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1887 (by omega) (by omega)))
                  else
                    (if h : i < 143136 then (if h : i < 143083 then checkRangeFast_sound ch2B_pe_chk_1888 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1889 (by omega) (by omega)) else (if h : i < 143180 then checkRangeFast_sound ch2B_pe_chk_1890 (by omega) (by omega) else (if h : i < 143275 then checkRangeFast_sound ch2B_pe_chk_1891 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1892 (by omega) (by omega))))
              else
                if h : i < 143889 then
                  if h : i < 143576 then
                    (if h : i < 143440 then (if h : i < 143394 then checkRangeFast_sound ch2B_pe_chk_1893 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1894 (by omega) (by omega)) else (if h : i < 143482 then checkRangeFast_sound ch2B_pe_chk_1895 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1896 (by omega) (by omega)))
                  else
                    (if h : i < 143699 then (if h : i < 143644 then checkRangeFast_sound ch2B_pe_chk_1897 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1898 (by omega) (by omega)) else (if h : i < 143747 then checkRangeFast_sound ch2B_pe_chk_1899 (by omega) (by omega) else (if h : i < 143830 then checkRangeFast_sound ch2B_pe_chk_1900 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1901 (by omega) (by omega))))
                else
                  if h : i < 144139 then
                    (if h : i < 144020 then (if h : i < 143944 then checkRangeFast_sound ch2B_pe_chk_1902 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1903 (by omega) (by omega)) else (if h : i < 144081 then checkRangeFast_sound ch2B_pe_chk_1904 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1905 (by omega) (by omega)))
                  else
                    (if h : i < 144265 then (if h : i < 144195 then checkRangeFast_sound ch2B_pe_chk_1906 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1907 (by omega) (by omega)) else (if h : i < 144334 then checkRangeFast_sound ch2B_pe_chk_1908 (by omega) (by omega) else (if h : i < 144414 then checkRangeFast_sound ch2B_pe_chk_1909 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1910 (by omega) (by omega))))
      else
        if h : i < 161431 then
          if h : i < 152773 then
            if h : i < 148628 then
              if h : i < 146604 then
                if h : i < 145565 then
                  (if h : i < 145092 then (if h : i < 144798 then (if h : i < 144709 then checkRangeFast_sound ch2B_pe_chk_1911 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1912 (by omega) (by omega)) else (if h : i < 144936 then checkRangeFast_sound ch2B_pe_chk_1913 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1914 (by omega) (by omega))) else (if h : i < 145319 then (if h : i < 145241 then checkRangeFast_sound ch2B_pe_chk_1915 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1916 (by omega) (by omega)) else (if h : i < 145472 then checkRangeFast_sound ch2B_pe_chk_1917 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1918 (by omega) (by omega))))
                else
                  if h : i < 146021 then
                    (if h : i < 145774 then (if h : i < 145677 then checkRangeFast_sound ch2B_pe_chk_1919 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1920 (by omega) (by omega)) else (if h : i < 145887 then checkRangeFast_sound ch2B_pe_chk_1921 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1922 (by omega) (by omega)))
                  else
                    (if h : i < 146275 then (if h : i < 146135 then checkRangeFast_sound ch2B_pe_chk_1923 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1924 (by omega) (by omega)) else (if h : i < 146378 then checkRangeFast_sound ch2B_pe_chk_1925 (by omega) (by omega) else (if h : i < 146433 then checkRangeFast_sound ch2B_pe_chk_1926 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1927 (by omega) (by omega))))
              else
                if h : i < 147488 then
                  (if h : i < 147038 then (if h : i < 146821 then (if h : i < 146695 then checkRangeFast_sound ch2B_pe_chk_1928 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1929 (by omega) (by omega)) else (if h : i < 146954 then checkRangeFast_sound ch2B_pe_chk_1930 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1931 (by omega) (by omega))) else (if h : i < 147269 then (if h : i < 147166 then checkRangeFast_sound ch2B_pe_chk_1932 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1933 (by omega) (by omega)) else (if h : i < 147378 then checkRangeFast_sound ch2B_pe_chk_1934 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1935 (by omega) (by omega))))
                else
                  if h : i < 147953 then
                    (if h : i < 147709 then (if h : i < 147610 then checkRangeFast_sound ch2B_pe_chk_1936 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1937 (by omega) (by omega)) else (if h : i < 147853 then checkRangeFast_sound ch2B_pe_chk_1938 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1939 (by omega) (by omega)))
                  else
                    (if h : i < 148290 then (if h : i < 148115 then checkRangeFast_sound ch2B_pe_chk_1940 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1941 (by omega) (by omega)) else (if h : i < 148435 then checkRangeFast_sound ch2B_pe_chk_1942 (by omega) (by omega) else (if h : i < 148546 then checkRangeFast_sound ch2B_pe_chk_1943 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1944 (by omega) (by omega))))
            else
              if h : i < 150504 then
                if h : i < 149556 then
                  (if h : i < 149097 then (if h : i < 148860 then (if h : i < 148752 then checkRangeFast_sound ch2B_pe_chk_1945 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1946 (by omega) (by omega)) else (if h : i < 148980 then checkRangeFast_sound ch2B_pe_chk_1947 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1948 (by omega) (by omega))) else (if h : i < 149330 then (if h : i < 149224 then checkRangeFast_sound ch2B_pe_chk_1949 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1950 (by omega) (by omega)) else (if h : i < 149421 then checkRangeFast_sound ch2B_pe_chk_1951 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1952 (by omega) (by omega))))
                else
                  if h : i < 149945 then
                    (if h : i < 149758 then (if h : i < 149631 then checkRangeFast_sound ch2B_pe_chk_1953 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1954 (by omega) (by omega)) else (if h : i < 149869 then checkRangeFast_sound ch2B_pe_chk_1955 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1956 (by omega) (by omega)))
                  else
                    (if h : i < 150181 then (if h : i < 150091 then checkRangeFast_sound ch2B_pe_chk_1957 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1958 (by omega) (by omega)) else (if h : i < 150270 then checkRangeFast_sound ch2B_pe_chk_1959 (by omega) (by omega) else (if h : i < 150379 then checkRangeFast_sound ch2B_pe_chk_1960 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1961 (by omega) (by omega))))
              else
                if h : i < 151420 then
                  (if h : i < 150923 then (if h : i < 150687 then (if h : i < 150587 then checkRangeFast_sound ch2B_pe_chk_1962 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1963 (by omega) (by omega)) else (if h : i < 150828 then checkRangeFast_sound ch2B_pe_chk_1964 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1965 (by omega) (by omega))) else (if h : i < 151145 then (if h : i < 151036 then checkRangeFast_sound ch2B_pe_chk_1966 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1967 (by omega) (by omega)) else (if h : i < 151259 then checkRangeFast_sound ch2B_pe_chk_1968 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1969 (by omega) (by omega))))
                else
                  if h : i < 151938 then
                    (if h : i < 151689 then (if h : i < 151552 then checkRangeFast_sound ch2B_pe_chk_1970 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1971 (by omega) (by omega)) else (if h : i < 151793 then checkRangeFast_sound ch2B_pe_chk_1972 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1973 (by omega) (by omega)))
                  else
                    (if h : i < 152325 then (if h : i < 152081 then checkRangeFast_sound ch2B_pe_chk_1974 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1975 (by omega) (by omega)) else (if h : i < 152463 then checkRangeFast_sound ch2B_pe_chk_1976 (by omega) (by omega) else (if h : i < 152620 then checkRangeFast_sound ch2B_pe_chk_1977 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1978 (by omega) (by omega))))
          else
            if h : i < 157418 then
              if h : i < 154910 then
                if h : i < 153750 then
                  (if h : i < 153266 then (if h : i < 153001 then (if h : i < 152872 then checkRangeFast_sound ch2B_pe_chk_1979 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1980 (by omega) (by omega)) else (if h : i < 153110 then checkRangeFast_sound ch2B_pe_chk_1981 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1982 (by omega) (by omega))) else (if h : i < 153496 then (if h : i < 153350 then checkRangeFast_sound ch2B_pe_chk_1983 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1984 (by omega) (by omega)) else (if h : i < 153629 then checkRangeFast_sound ch2B_pe_chk_1985 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1986 (by omega) (by omega))))
                else
                  if h : i < 154237 then
                    (if h : i < 154012 then (if h : i < 153879 then checkRangeFast_sound ch2B_pe_chk_1987 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1988 (by omega) (by omega)) else (if h : i < 154114 then checkRangeFast_sound ch2B_pe_chk_1989 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1990 (by omega) (by omega)))
                  else
                    (if h : i < 154487 then (if h : i < 154368 then checkRangeFast_sound ch2B_pe_chk_1991 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1992 (by omega) (by omega)) else (if h : i < 154623 then checkRangeFast_sound ch2B_pe_chk_1993 (by omega) (by omega) else (if h : i < 154756 then checkRangeFast_sound ch2B_pe_chk_1994 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1995 (by omega) (by omega))))
              else
                if h : i < 156130 then
                  (if h : i < 155563 then (if h : i < 155233 then (if h : i < 155073 then checkRangeFast_sound ch2B_pe_chk_1996 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1997 (by omega) (by omega)) else (if h : i < 155401 then checkRangeFast_sound ch2B_pe_chk_1998 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_1999 (by omega) (by omega))) else (if h : i < 155830 then (if h : i < 155696 then checkRangeFast_sound ch2B_pe_chk_2000 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2001 (by omega) (by omega)) else (if h : i < 156029 then checkRangeFast_sound ch2B_pe_chk_2002 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2003 (by omega) (by omega))))
                else
                  if h : i < 156639 then
                    (if h : i < 156401 then (if h : i < 156248 then checkRangeFast_sound ch2B_pe_chk_2004 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2005 (by omega) (by omega)) else (if h : i < 156531 then checkRangeFast_sound ch2B_pe_chk_2006 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2007 (by omega) (by omega)))
                  else
                    (if h : i < 156958 then (if h : i < 156797 then checkRangeFast_sound ch2B_pe_chk_2008 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2009 (by omega) (by omega)) else (if h : i < 157070 then checkRangeFast_sound ch2B_pe_chk_2010 (by omega) (by omega) else (if h : i < 157234 then checkRangeFast_sound ch2B_pe_chk_2011 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2012 (by omega) (by omega))))
            else
              if h : i < 159613 then
                if h : i < 158703 then
                  (if h : i < 158047 then (if h : i < 157716 then (if h : i < 157565 then checkRangeFast_sound ch2B_pe_chk_2013 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2014 (by omega) (by omega)) else (if h : i < 157877 then checkRangeFast_sound ch2B_pe_chk_2015 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2016 (by omega) (by omega))) else (if h : i < 158431 then (if h : i < 158251 then checkRangeFast_sound ch2B_pe_chk_2017 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2018 (by omega) (by omega)) else (if h : i < 158555 then checkRangeFast_sound ch2B_pe_chk_2019 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2020 (by omega) (by omega))))
                else
                  if h : i < 159136 then
                    (if h : i < 158931 then (if h : i < 158818 then checkRangeFast_sound ch2B_pe_chk_2021 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2022 (by omega) (by omega)) else (if h : i < 159034 then checkRangeFast_sound ch2B_pe_chk_2023 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2024 (by omega) (by omega)))
                  else
                    (if h : i < 159327 then (if h : i < 159222 then checkRangeFast_sound ch2B_pe_chk_2025 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2026 (by omega) (by omega)) else (if h : i < 159417 then checkRangeFast_sound ch2B_pe_chk_2027 (by omega) (by omega) else (if h : i < 159499 then checkRangeFast_sound ch2B_pe_chk_2028 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2029 (by omega) (by omega))))
              else
                if h : i < 160579 then
                  if h : i < 160105 then
                    (if h : i < 159824 then (if h : i < 159702 then checkRangeFast_sound ch2B_pe_chk_2030 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2031 (by omega) (by omega)) else (if h : i < 159967 then checkRangeFast_sound ch2B_pe_chk_2032 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2033 (by omega) (by omega)))
                  else
                    (if h : i < 160353 then (if h : i < 160216 then checkRangeFast_sound ch2B_pe_chk_2034 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2035 (by omega) (by omega)) else (if h : i < 160416 then checkRangeFast_sound ch2B_pe_chk_2036 (by omega) (by omega) else (if h : i < 160496 then checkRangeFast_sound ch2B_pe_chk_2037 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2038 (by omega) (by omega))))
                else
                  if h : i < 160911 then
                    (if h : i < 160741 then (if h : i < 160664 then checkRangeFast_sound ch2B_pe_chk_2039 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2040 (by omega) (by omega)) else (if h : i < 160817 then checkRangeFast_sound ch2B_pe_chk_2041 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2042 (by omega) (by omega)))
                  else
                    (if h : i < 161082 then (if h : i < 160971 then checkRangeFast_sound ch2B_pe_chk_2043 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2044 (by omega) (by omega)) else (if h : i < 161183 then checkRangeFast_sound ch2B_pe_chk_2045 (by omega) (by omega) else (if h : i < 161318 then checkRangeFast_sound ch2B_pe_chk_2046 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2047 (by omega) (by omega))))
        else
          if h : i < 168341 then
            if h : i < 164837 then
              if h : i < 162894 then
                if h : i < 162131 then
                  (if h : i < 161751 then (if h : i < 161593 then (if h : i < 161516 then checkRangeFast_sound ch2B_pe_chk_2048 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2049 (by omega) (by omega)) else (if h : i < 161695 then checkRangeFast_sound ch2B_pe_chk_2050 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2051 (by omega) (by omega))) else (if h : i < 161935 then (if h : i < 161828 then checkRangeFast_sound ch2B_pe_chk_2052 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2053 (by omega) (by omega)) else (if h : i < 162026 then checkRangeFast_sound ch2B_pe_chk_2054 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2055 (by omega) (by omega))))
                else
                  if h : i < 162421 then
                    (if h : i < 162255 then (if h : i < 162186 then checkRangeFast_sound ch2B_pe_chk_2056 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2057 (by omega) (by omega)) else (if h : i < 162326 then checkRangeFast_sound ch2B_pe_chk_2058 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2059 (by omega) (by omega)))
                  else
                    (if h : i < 162530 then (if h : i < 162469 then checkRangeFast_sound ch2B_pe_chk_2060 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2061 (by omega) (by omega)) else (if h : i < 162638 then checkRangeFast_sound ch2B_pe_chk_2062 (by omega) (by omega) else (if h : i < 162778 then checkRangeFast_sound ch2B_pe_chk_2063 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2064 (by omega) (by omega))))
              else
                if h : i < 163948 then
                  (if h : i < 163479 then (if h : i < 163187 then (if h : i < 163036 then checkRangeFast_sound ch2B_pe_chk_2065 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2066 (by omega) (by omega)) else (if h : i < 163317 then checkRangeFast_sound ch2B_pe_chk_2067 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2068 (by omega) (by omega))) else (if h : i < 163719 then (if h : i < 163583 then checkRangeFast_sound ch2B_pe_chk_2069 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2070 (by omega) (by omega)) else (if h : i < 163813 then checkRangeFast_sound ch2B_pe_chk_2071 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2072 (by omega) (by omega))))
                else
                  if h : i < 164454 then
                    (if h : i < 164225 then (if h : i < 164082 then checkRangeFast_sound ch2B_pe_chk_2073 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2074 (by omega) (by omega)) else (if h : i < 164342 then checkRangeFast_sound ch2B_pe_chk_2075 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2076 (by omega) (by omega)))
                  else
                    (if h : i < 164617 then (if h : i < 164547 then checkRangeFast_sound ch2B_pe_chk_2077 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2078 (by omega) (by omega)) else (if h : i < 164705 then checkRangeFast_sound ch2B_pe_chk_2079 (by omega) (by omega) else (if h : i < 164755 then checkRangeFast_sound ch2B_pe_chk_2080 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2081 (by omega) (by omega))))
            else
              if h : i < 166497 then
                if h : i < 165502 then
                  (if h : i < 165145 then (if h : i < 164972 then (if h : i < 164893 then checkRangeFast_sound ch2B_pe_chk_2082 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2083 (by omega) (by omega)) else (if h : i < 165071 then checkRangeFast_sound ch2B_pe_chk_2084 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2085 (by omega) (by omega))) else (if h : i < 165290 then (if h : i < 165209 then checkRangeFast_sound ch2B_pe_chk_2086 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2087 (by omega) (by omega)) else (if h : i < 165371 then checkRangeFast_sound ch2B_pe_chk_2088 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2089 (by omega) (by omega))))
                else
                  if h : i < 165976 then
                    (if h : i < 165754 then (if h : i < 165627 then checkRangeFast_sound ch2B_pe_chk_2090 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2091 (by omega) (by omega)) else (if h : i < 165854 then checkRangeFast_sound ch2B_pe_chk_2092 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2093 (by omega) (by omega)))
                  else
                    (if h : i < 166253 then (if h : i < 166118 then checkRangeFast_sound ch2B_pe_chk_2094 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2095 (by omega) (by omega)) else (if h : i < 166345 then checkRangeFast_sound ch2B_pe_chk_2096 (by omega) (by omega) else (if h : i < 166421 then checkRangeFast_sound ch2B_pe_chk_2097 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2098 (by omega) (by omega))))
              else
                if h : i < 167552 then
                  (if h : i < 167028 then (if h : i < 166746 then (if h : i < 166609 then checkRangeFast_sound ch2B_pe_chk_2099 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2100 (by omega) (by omega)) else (if h : i < 166884 then checkRangeFast_sound ch2B_pe_chk_2101 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2102 (by omega) (by omega))) else (if h : i < 167256 then (if h : i < 167118 then checkRangeFast_sound ch2B_pe_chk_2103 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2104 (by omega) (by omega)) else (if h : i < 167402 then checkRangeFast_sound ch2B_pe_chk_2105 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2106 (by omega) (by omega))))
                else
                  if h : i < 167910 then
                    (if h : i < 167741 then (if h : i < 167673 then checkRangeFast_sound ch2B_pe_chk_2107 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2108 (by omega) (by omega)) else (if h : i < 167824 then checkRangeFast_sound ch2B_pe_chk_2109 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2110 (by omega) (by omega)))
                  else
                    (if h : i < 168077 then (if h : i < 167992 then checkRangeFast_sound ch2B_pe_chk_2111 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2112 (by omega) (by omega)) else (if h : i < 168171 then checkRangeFast_sound ch2B_pe_chk_2113 (by omega) (by omega) else (if h : i < 168261 then checkRangeFast_sound ch2B_pe_chk_2114 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2115 (by omega) (by omega))))
          else
            if h : i < 172847 then
              if h : i < 170661 then
                if h : i < 169231 then
                  (if h : i < 168780 then (if h : i < 168518 then (if h : i < 168418 then checkRangeFast_sound ch2B_pe_chk_2116 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2117 (by omega) (by omega)) else (if h : i < 168635 then checkRangeFast_sound ch2B_pe_chk_2118 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2119 (by omega) (by omega))) else (if h : i < 168930 then (if h : i < 168854 then checkRangeFast_sound ch2B_pe_chk_2120 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2121 (by omega) (by omega)) else (if h : i < 169067 then checkRangeFast_sound ch2B_pe_chk_2122 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2123 (by omega) (by omega))))
                else
                  if h : i < 169807 then
                    (if h : i < 169500 then (if h : i < 169362 then checkRangeFast_sound ch2B_pe_chk_2124 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2125 (by omega) (by omega)) else (if h : i < 169665 then checkRangeFast_sound ch2B_pe_chk_2126 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2127 (by omega) (by omega)))
                  else
                    (if h : i < 170107 then (if h : i < 169943 then checkRangeFast_sound ch2B_pe_chk_2128 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2129 (by omega) (by omega)) else (if h : i < 170274 then checkRangeFast_sound ch2B_pe_chk_2130 (by omega) (by omega) else (if h : i < 170556 then checkRangeFast_sound ch2B_pe_chk_2131 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2132 (by omega) (by omega))))
              else
                if h : i < 171668 then
                  (if h : i < 171109 then (if h : i < 170872 then (if h : i < 170750 then checkRangeFast_sound ch2B_pe_chk_2133 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2134 (by omega) (by omega)) else (if h : i < 170980 then checkRangeFast_sound ch2B_pe_chk_2135 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2136 (by omega) (by omega))) else (if h : i < 171403 then (if h : i < 171247 then checkRangeFast_sound ch2B_pe_chk_2137 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2138 (by omega) (by omega)) else (if h : i < 171520 then checkRangeFast_sound ch2B_pe_chk_2139 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2140 (by omega) (by omega))))
                else
                  if h : i < 172287 then
                    (if h : i < 172018 then (if h : i < 171862 then checkRangeFast_sound ch2B_pe_chk_2141 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2142 (by omega) (by omega)) else (if h : i < 172153 then checkRangeFast_sound ch2B_pe_chk_2143 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2144 (by omega) (by omega)))
                  else
                    (if h : i < 172542 then (if h : i < 172410 then checkRangeFast_sound ch2B_pe_chk_2145 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2146 (by omega) (by omega)) else (if h : i < 172664 then checkRangeFast_sound ch2B_pe_chk_2147 (by omega) (by omega) else (if h : i < 172762 then checkRangeFast_sound ch2B_pe_chk_2148 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2149 (by omega) (by omega))))
            else
              if h : i < 174692 then
                if h : i < 173793 then
                  (if h : i < 173348 then (if h : i < 173089 then (if h : i < 172979 then checkRangeFast_sound ch2B_pe_chk_2150 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2151 (by omega) (by omega)) else (if h : i < 173223 then checkRangeFast_sound ch2B_pe_chk_2152 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2153 (by omega) (by omega))) else (if h : i < 173579 then (if h : i < 173464 then checkRangeFast_sound ch2B_pe_chk_2154 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2155 (by omega) (by omega)) else (if h : i < 173674 then checkRangeFast_sound ch2B_pe_chk_2156 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2157 (by omega) (by omega))))
                else
                  if h : i < 174229 then
                    (if h : i < 174017 then (if h : i < 173907 then checkRangeFast_sound ch2B_pe_chk_2158 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2159 (by omega) (by omega)) else (if h : i < 174118 then checkRangeFast_sound ch2B_pe_chk_2160 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2161 (by omega) (by omega)))
                  else
                    (if h : i < 174407 then (if h : i < 174310 then checkRangeFast_sound ch2B_pe_chk_2162 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2163 (by omega) (by omega)) else (if h : i < 174508 then checkRangeFast_sound ch2B_pe_chk_2164 (by omega) (by omega) else (if h : i < 174589 then checkRangeFast_sound ch2B_pe_chk_2165 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2166 (by omega) (by omega))))
              else
                if h : i < 175600 then
                  if h : i < 175126 then
                    (if h : i < 174922 then (if h : i < 174793 then checkRangeFast_sound ch2B_pe_chk_2167 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2168 (by omega) (by omega)) else (if h : i < 175022 then checkRangeFast_sound ch2B_pe_chk_2169 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2170 (by omega) (by omega)))
                  else
                    (if h : i < 175353 then (if h : i < 175247 then checkRangeFast_sound ch2B_pe_chk_2171 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2172 (by omega) (by omega)) else (if h : i < 175460 then checkRangeFast_sound ch2B_pe_chk_2173 (by omega) (by omega) else (if h : i < 175522 then checkRangeFast_sound ch2B_pe_chk_2174 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2175 (by omega) (by omega))))
                else
                  if h : i < 175965 then
                    (if h : i < 175772 then (if h : i < 175687 then checkRangeFast_sound ch2B_pe_chk_2176 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2177 (by omega) (by omega)) else (if h : i < 175882 then checkRangeFast_sound ch2B_pe_chk_2178 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2179 (by omega) (by omega)))
                  else
                    (if h : i < 176272 then (if h : i < 176072 then checkRangeFast_sound ch2B_pe_chk_2180 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2181 (by omega) (by omega)) else (if h : i < 176452 then checkRangeFast_sound ch2B_pe_chk_2182 (by omega) (by omega) else (if h : i < 176660 then checkRangeFast_sound ch2B_pe_chk_2183 (by omega) (by omega) else checkRangeFast_sound ch2B_pe_chk_2184 (by omega) (by omega))))

private theorem ch2B_pe_all : ∀ i < 176857, (checkPEdgeByVStepAt ch2B_Mv ch2B_pools ch2B_vStep ch2B_peByP1) i = true := fun i hi =>
  if h1 : i < 91306 then
    if h2 : i < 50880 then ch2B_pe_all_0 i h2 else ch2B_pe_all_1 i (by omega) h1
  else
    if h2 : i < 126558 then ch2B_pe_all_2 i (by omega) h2 else ch2B_pe_all_3 i (by omega) hi

private theorem ch2B_node_all : ∀ i < 1084256, (ch2B_checkNodeAll) i = true := fun i hi =>
  if h : i < 242864 then
    if h : i < 119766 then
      if h : i < 59566 then
        if h : i < 28878 then
          if h : i < 13326 then
            if h : i < 6804 then
              if h : i < 3534 then
                (if h : i < 1651 then (if h : i < 619 then checkRangeFast_sound ch2B_node_chk_0 (by omega) (by omega) else (if h : i < 1169 then checkRangeFast_sound ch2B_node_chk_1 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_2 (by omega) (by omega))) else (if h : i < 2573 then (if h : i < 2129 then checkRangeFast_sound ch2B_node_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_4 (by omega) (by omega)) else (if h : i < 3060 then checkRangeFast_sound ch2B_node_chk_5 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_6 (by omega) (by omega))))
              else
                (if h : i < 4950 then (if h : i < 3982 then checkRangeFast_sound ch2B_node_chk_7 (by omega) (by omega) else (if h : i < 4427 then checkRangeFast_sound ch2B_node_chk_8 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_9 (by omega) (by omega))) else (if h : i < 5876 then (if h : i < 5396 then checkRangeFast_sound ch2B_node_chk_10 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_11 (by omega) (by omega)) else (if h : i < 6323 then checkRangeFast_sound ch2B_node_chk_12 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_13 (by omega) (by omega))))
            else
              if h : i < 10064 then
                (if h : i < 8212 then (if h : i < 7250 then checkRangeFast_sound ch2B_node_chk_14 (by omega) (by omega) else (if h : i < 7731 then checkRangeFast_sound ch2B_node_chk_15 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_16 (by omega) (by omega))) else (if h : i < 9137 then (if h : i < 8658 then checkRangeFast_sound ch2B_node_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_18 (by omega) (by omega)) else (if h : i < 9620 then checkRangeFast_sound ch2B_node_chk_19 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_20 (by omega) (by omega))))
              else
                (if h : i < 11472 then (if h : i < 10547 then checkRangeFast_sound ch2B_node_chk_21 (by omega) (by omega) else (if h : i < 10991 then checkRangeFast_sound ch2B_node_chk_22 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_23 (by omega) (by omega))) else (if h : i < 12399 then (if h : i < 11918 then checkRangeFast_sound ch2B_node_chk_24 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_25 (by omega) (by omega)) else (if h : i < 12879 then checkRangeFast_sound ch2B_node_chk_26 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_27 (by omega) (by omega))))
          else
            if h : i < 22321 then
              if h : i < 16588 then
                (if h : i < 14733 then (if h : i < 13807 then checkRangeFast_sound ch2B_node_chk_28 (by omega) (by omega) else (if h : i < 14260 then checkRangeFast_sound ch2B_node_chk_29 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_30 (by omega) (by omega))) else (if h : i < 15660 then (if h : i < 15214 then checkRangeFast_sound ch2B_node_chk_31 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_32 (by omega) (by omega)) else (if h : i < 16141 then checkRangeFast_sound ch2B_node_chk_33 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_34 (by omega) (by omega))))
              else
                (if h : i < 18272 then (if h : i < 17070 then checkRangeFast_sound ch2B_node_chk_35 (by omega) (by omega) else (if h : i < 17596 then checkRangeFast_sound ch2B_node_chk_36 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_37 (by omega) (by omega))) else (if h : i < 20798 then (if h : i < 18767 then checkRangeFast_sound ch2B_node_chk_38 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_39 (by omega) (by omega)) else (if h : i < 21572 then checkRangeFast_sound ch2B_node_chk_40 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_41 (by omega) (by omega))))
            else
              if h : i < 25615 then
                (if h : i < 23726 then (if h : i < 22799 then checkRangeFast_sound ch2B_node_chk_42 (by omega) (by omega) else (if h : i < 23280 then checkRangeFast_sound ch2B_node_chk_43 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_44 (by omega) (by omega))) else (if h : i < 24654 then (if h : i < 24207 then checkRangeFast_sound ch2B_node_chk_45 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_46 (by omega) (by omega)) else (if h : i < 25136 then checkRangeFast_sound ch2B_node_chk_47 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_48 (by omega) (by omega))))
              else
                (if h : i < 26992 then (if h : i < 26063 then checkRangeFast_sound ch2B_node_chk_49 (by omega) (by omega) else (if h : i < 26544 then checkRangeFast_sound ch2B_node_chk_50 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_51 (by omega) (by omega))) else (if h : i < 27951 then (if h : i < 27470 then checkRangeFast_sound ch2B_node_chk_52 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_53 (by omega) (by omega)) else (if h : i < 28397 then checkRangeFast_sound ch2B_node_chk_54 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_55 (by omega) (by omega))))
        else
          if h : i < 44221 then
            if h : i < 35634 then
              if h : i < 32139 then
                (if h : i < 30286 then (if h : i < 29322 then checkRangeFast_sound ch2B_node_chk_56 (by omega) (by omega) else (if h : i < 29803 then checkRangeFast_sound ch2B_node_chk_57 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_58 (by omega) (by omega))) else (if h : i < 31211 then (if h : i < 30731 then checkRangeFast_sound ch2B_node_chk_59 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_60 (by omega) (by omega)) else (if h : i < 31658 then checkRangeFast_sound ch2B_node_chk_61 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_62 (by omega) (by omega))))
              else
                (if h : i < 33546 then (if h : i < 32621 then checkRangeFast_sound ch2B_node_chk_63 (by omega) (by omega) else (if h : i < 33066 then checkRangeFast_sound ch2B_node_chk_64 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_65 (by omega) (by omega))) else (if h : i < 34474 then (if h : i < 33993 then checkRangeFast_sound ch2B_node_chk_66 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_67 (by omega) (by omega)) else (if h : i < 34923 then checkRangeFast_sound ch2B_node_chk_68 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_69 (by omega) (by omega))))
            else
              if h : i < 40959 then
                (if h : i < 38642 then (if h : i < 37242 then checkRangeFast_sound ch2B_node_chk_70 (by omega) (by omega) else (if h : i < 37985 then checkRangeFast_sound ch2B_node_chk_71 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_72 (by omega) (by omega))) else (if h : i < 40032 then (if h : i < 39402 then checkRangeFast_sound ch2B_node_chk_73 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_74 (by omega) (by omega)) else (if h : i < 40479 then checkRangeFast_sound ch2B_node_chk_75 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_76 (by omega) (by omega))))
              else
                (if h : i < 42367 then (if h : i < 41405 then checkRangeFast_sound ch2B_node_chk_77 (by omega) (by omega) else (if h : i < 41886 then checkRangeFast_sound ch2B_node_chk_78 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_79 (by omega) (by omega))) else (if h : i < 43294 then (if h : i < 42813 then checkRangeFast_sound ch2B_node_chk_80 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_81 (by omega) (by omega)) else (if h : i < 43743 then checkRangeFast_sound ch2B_node_chk_82 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_83 (by omega) (by omega))))
          else
            if h : i < 50744 then
              if h : i < 47484 then
                (if h : i < 45629 then (if h : i < 44701 then checkRangeFast_sound ch2B_node_chk_84 (by omega) (by omega) else (if h : i < 45148 then checkRangeFast_sound ch2B_node_chk_85 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_86 (by omega) (by omega))) else (if h : i < 46556 then (if h : i < 46075 then checkRangeFast_sound ch2B_node_chk_87 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_88 (by omega) (by omega)) else (if h : i < 47037 then checkRangeFast_sound ch2B_node_chk_89 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_90 (by omega) (by omega))))
              else
                (if h : i < 48890 then (if h : i < 47964 then checkRangeFast_sound ch2B_node_chk_91 (by omega) (by omega) else (if h : i < 48411 then checkRangeFast_sound ch2B_node_chk_92 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_93 (by omega) (by omega))) else (if h : i < 49817 then (if h : i < 49373 then checkRangeFast_sound ch2B_node_chk_94 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_95 (by omega) (by omega)) else (if h : i < 50298 then checkRangeFast_sound ch2B_node_chk_96 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_97 (by omega) (by omega))))
            else
              if h : i < 55664 then
                (if h : i < 52153 then (if h : i < 51225 then checkRangeFast_sound ch2B_node_chk_98 (by omega) (by omega) else (if h : i < 51713 then checkRangeFast_sound ch2B_node_chk_99 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_100 (by omega) (by omega))) else (if h : i < 53704 then (if h : i < 52736 then checkRangeFast_sound ch2B_node_chk_101 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_102 (by omega) (by omega)) else (if h : i < 55069 then checkRangeFast_sound ch2B_node_chk_103 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_104 (by omega) (by omega))))
              else
                (if h : i < 57713 then (if h : i < 56449 then checkRangeFast_sound ch2B_node_chk_105 (by omega) (by omega) else (if h : i < 57233 then checkRangeFast_sound ch2B_node_chk_106 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_107 (by omega) (by omega))) else (if h : i < 58640 then (if h : i < 58197 then checkRangeFast_sound ch2B_node_chk_108 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_109 (by omega) (by omega)) else (if h : i < 59122 then checkRangeFast_sound ch2B_node_chk_110 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_111 (by omega) (by omega))))
      else
        if h : i < 88293 then
          if h : i < 74946 then
            if h : i < 66125 then
              if h : i < 62865 then
                (if h : i < 60975 then (if h : i < 60047 then checkRangeFast_sound ch2B_node_chk_112 (by omega) (by omega) else (if h : i < 60530 then checkRangeFast_sound ch2B_node_chk_113 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_114 (by omega) (by omega))) else (if h : i < 61902 then (if h : i < 61455 then checkRangeFast_sound ch2B_node_chk_115 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_116 (by omega) (by omega)) else (if h : i < 62383 then checkRangeFast_sound ch2B_node_chk_117 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_118 (by omega) (by omega))))
              else
                (if h : i < 64237 then (if h : i < 63310 then checkRangeFast_sound ch2B_node_chk_119 (by omega) (by omega) else (if h : i < 63790 then checkRangeFast_sound ch2B_node_chk_120 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_121 (by omega) (by omega))) else (if h : i < 65167 then (if h : i < 64718 then checkRangeFast_sound ch2B_node_chk_122 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_123 (by omega) (by omega)) else (if h : i < 65645 then checkRangeFast_sound ch2B_node_chk_124 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_125 (by omega) (by omega))))
            else
              if h : i < 69389 then
                (if h : i < 67501 then (if h : i < 66572 then checkRangeFast_sound ch2B_node_chk_126 (by omega) (by omega) else (if h : i < 67053 then checkRangeFast_sound ch2B_node_chk_127 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_128 (by omega) (by omega))) else (if h : i < 68461 then (if h : i < 67980 then checkRangeFast_sound ch2B_node_chk_129 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_130 (by omega) (by omega)) else (if h : i < 68908 then checkRangeFast_sound ch2B_node_chk_131 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_132 (by omega) (by omega))))
              else
                (if h : i < 72098 then (if h : i < 69835 then checkRangeFast_sound ch2B_node_chk_133 (by omega) (by omega) else (if h : i < 70516 then checkRangeFast_sound ch2B_node_chk_134 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_135 (by omega) (by omega))) else (if h : i < 73489 then (if h : i < 72898 then checkRangeFast_sound ch2B_node_chk_136 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_137 (by omega) (by omega)) else (if h : i < 74279 then checkRangeFast_sound ch2B_node_chk_138 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_139 (by omega) (by omega))))
          else
            if h : i < 81467 then
              if h : i < 78206 then
                (if h : i < 76319 then (if h : i < 75393 then checkRangeFast_sound ch2B_node_chk_140 (by omega) (by omega) else (if h : i < 75873 then checkRangeFast_sound ch2B_node_chk_141 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_142 (by omega) (by omega))) else (if h : i < 77248 then (if h : i < 76800 then checkRangeFast_sound ch2B_node_chk_143 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_144 (by omega) (by omega)) else (if h : i < 77727 then checkRangeFast_sound ch2B_node_chk_145 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_146 (by omega) (by omega))))
              else
                (if h : i < 79615 then (if h : i < 78654 then checkRangeFast_sound ch2B_node_chk_147 (by omega) (by omega) else (if h : i < 79132 then checkRangeFast_sound ch2B_node_chk_148 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_149 (by omega) (by omega))) else (if h : i < 80540 then (if h : i < 80059 then checkRangeFast_sound ch2B_node_chk_150 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_151 (by omega) (by omega)) else (if h : i < 80986 then checkRangeFast_sound ch2B_node_chk_152 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_153 (by omega) (by omega))))
            else
              if h : i < 84728 then
                (if h : i < 82874 then (if h : i < 81946 then checkRangeFast_sound ch2B_node_chk_154 (by omega) (by omega) else (if h : i < 82393 then checkRangeFast_sound ch2B_node_chk_155 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_156 (by omega) (by omega))) else (if h : i < 83800 then (if h : i < 83320 then checkRangeFast_sound ch2B_node_chk_157 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_158 (by omega) (by omega)) else (if h : i < 84282 then checkRangeFast_sound ch2B_node_chk_159 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_160 (by omega) (by omega))))
              else
                (if h : i < 86137 then (if h : i < 85209 then checkRangeFast_sound ch2B_node_chk_161 (by omega) (by omega) else (if h : i < 85655 then checkRangeFast_sound ch2B_node_chk_162 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_163 (by omega) (by omega))) else (if h : i < 87064 then (if h : i < 86582 then checkRangeFast_sound ch2B_node_chk_164 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_165 (by omega) (by omega)) else (if h : i < 87612 then checkRangeFast_sound ch2B_node_chk_166 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_167 (by omega) (by omega))))
        else
          if h : i < 103657 then
            if h : i < 97131 then
              if h : i < 93837 then
                (if h : i < 91798 then (if h : i < 89928 then checkRangeFast_sound ch2B_node_chk_168 (by omega) (by omega) else (if h : i < 91041 then checkRangeFast_sound ch2B_node_chk_169 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_170 (by omega) (by omega))) else (if h : i < 92911 then (if h : i < 92465 then checkRangeFast_sound ch2B_node_chk_171 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_172 (by omega) (by omega)) else (if h : i < 93390 then checkRangeFast_sound ch2B_node_chk_173 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_174 (by omega) (by omega))))
              else
                (if h : i < 95244 then (if h : i < 94317 then checkRangeFast_sound ch2B_node_chk_175 (by omega) (by omega) else (if h : i < 94803 then checkRangeFast_sound ch2B_node_chk_176 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_177 (by omega) (by omega))) else (if h : i < 96171 then (if h : i < 95724 then checkRangeFast_sound ch2B_node_chk_178 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_179 (by omega) (by omega)) else (if h : i < 96651 then checkRangeFast_sound ch2B_node_chk_180 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_181 (by omega) (by omega))))
            else
              if h : i < 100395 then
                (if h : i < 98505 then (if h : i < 97578 then checkRangeFast_sound ch2B_node_chk_182 (by omega) (by omega) else (if h : i < 98059 then checkRangeFast_sound ch2B_node_chk_183 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_184 (by omega) (by omega))) else (if h : i < 99468 then (if h : i < 98986 then checkRangeFast_sound ch2B_node_chk_185 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_186 (by omega) (by omega)) else (if h : i < 99914 then checkRangeFast_sound ch2B_node_chk_187 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_188 (by omega) (by omega))))
              else
                (if h : i < 101804 then (if h : i < 100842 then checkRangeFast_sound ch2B_node_chk_189 (by omega) (by omega) else (if h : i < 101324 then checkRangeFast_sound ch2B_node_chk_190 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_191 (by omega) (by omega))) else (if h : i < 102731 then (if h : i < 102250 then checkRangeFast_sound ch2B_node_chk_192 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_193 (by omega) (by omega)) else (if h : i < 103177 then checkRangeFast_sound ch2B_node_chk_194 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_195 (by omega) (by omega))))
          else
            if h : i < 112764 then
              if h : i < 109354 then
                (if h : i < 105148 then (if h : i < 104106 then checkRangeFast_sound ch2B_node_chk_196 (by omega) (by omega) else (if h : i < 104583 then checkRangeFast_sound ch2B_node_chk_197 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_198 (by omega) (by omega))) else (if h : i < 107460 then (if h : i < 105936 then checkRangeFast_sound ch2B_node_chk_199 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_200 (by omega) (by omega)) else (if h : i < 108598 then checkRangeFast_sound ch2B_node_chk_201 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_202 (by omega) (by omega))))
              else
                (if h : i < 110910 then (if h : i < 109984 then checkRangeFast_sound ch2B_node_chk_203 (by omega) (by omega) else (if h : i < 110430 then checkRangeFast_sound ch2B_node_chk_204 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_205 (by omega) (by omega))) else (if h : i < 111837 then (if h : i < 111356 then checkRangeFast_sound ch2B_node_chk_206 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_207 (by omega) (by omega)) else (if h : i < 112318 then checkRangeFast_sound ch2B_node_chk_208 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_209 (by omega) (by omega))))
            else
              if h : i < 116026 then
                (if h : i < 114172 then (if h : i < 113245 then checkRangeFast_sound ch2B_node_chk_210 (by omega) (by omega) else (if h : i < 113694 then checkRangeFast_sound ch2B_node_chk_211 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_212 (by omega) (by omega))) else (if h : i < 115099 then (if h : i < 114652 then checkRangeFast_sound ch2B_node_chk_213 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_214 (by omega) (by omega)) else (if h : i < 115580 then checkRangeFast_sound ch2B_node_chk_215 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_216 (by omega) (by omega))))
              else
                (if h : i < 117912 then (if h : i < 116987 then (if h : i < 116507 then checkRangeFast_sound ch2B_node_chk_217 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_218 (by omega) (by omega)) else (if h : i < 117434 then checkRangeFast_sound ch2B_node_chk_219 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_220 (by omega) (by omega))) else (if h : i < 118839 then (if h : i < 118360 then checkRangeFast_sound ch2B_node_chk_221 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_222 (by omega) (by omega)) else (if h : i < 119321 then checkRangeFast_sound ch2B_node_chk_223 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_224 (by omega) (by omega))))
    else
      if h : i < 182392 then
        if h : i < 151070 then
          if h : i < 135430 then
            if h : i < 128875 then
              if h : i < 123619 then
                (if h : i < 121173 then (if h : i < 120247 then checkRangeFast_sound ch2B_node_chk_225 (by omega) (by omega) else (if h : i < 120693 then checkRangeFast_sound ch2B_node_chk_226 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_227 (by omega) (by omega))) else (if h : i < 122100 then (if h : i < 121646 then checkRangeFast_sound ch2B_node_chk_228 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_229 (by omega) (by omega)) else (if h : i < 122680 then checkRangeFast_sound ch2B_node_chk_230 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_231 (by omega) (by omega))))
              else
                (if h : i < 126908 then (if h : i < 125015 then checkRangeFast_sound ch2B_node_chk_232 (by omega) (by omega) else (if h : i < 126126 then checkRangeFast_sound ch2B_node_chk_233 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_234 (by omega) (by omega))) else (if h : i < 127948 then (if h : i < 127501 then checkRangeFast_sound ch2B_node_chk_235 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_236 (by omega) (by omega)) else (if h : i < 128430 then checkRangeFast_sound ch2B_node_chk_237 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_238 (by omega) (by omega))))
            else
              if h : i < 132171 then
                (if h : i < 130283 then (if h : i < 129357 then checkRangeFast_sound ch2B_node_chk_239 (by omega) (by omega) else (if h : i < 129837 then checkRangeFast_sound ch2B_node_chk_240 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_241 (by omega) (by omega))) else (if h : i < 131246 then (if h : i < 130764 then checkRangeFast_sound ch2B_node_chk_242 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_243 (by omega) (by omega)) else (if h : i < 131691 then checkRangeFast_sound ch2B_node_chk_244 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_245 (by omega) (by omega))))
              else
                (if h : i < 133545 then (if h : i < 132616 then checkRangeFast_sound ch2B_node_chk_246 (by omega) (by omega) else (if h : i < 133096 then checkRangeFast_sound ch2B_node_chk_247 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_248 (by omega) (by omega))) else (if h : i < 134506 then (if h : i < 134023 then checkRangeFast_sound ch2B_node_chk_249 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_250 (by omega) (by omega)) else (if h : i < 134950 then checkRangeFast_sound ch2B_node_chk_251 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_252 (by omega) (by omega))))
          else
            if h : i < 144426 then
              if h : i < 138691 then
                (if h : i < 136837 then (if h : i < 135876 then checkRangeFast_sound ch2B_node_chk_253 (by omega) (by omega) else (if h : i < 136357 then checkRangeFast_sound ch2B_node_chk_254 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_255 (by omega) (by omega))) else (if h : i < 137764 then (if h : i < 137283 then checkRangeFast_sound ch2B_node_chk_256 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_257 (by omega) (by omega)) else (if h : i < 138209 then checkRangeFast_sound ch2B_node_chk_258 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_259 (by omega) (by omega))))
              else
                (if h : i < 140212 then (if h : i < 139173 then checkRangeFast_sound ch2B_node_chk_260 (by omega) (by omega) else (if h : i < 139618 then checkRangeFast_sound ch2B_node_chk_261 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_262 (by omega) (by omega))) else (if h : i < 142531 then (if h : i < 141299 then checkRangeFast_sound ch2B_node_chk_263 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_264 (by omega) (by omega)) else (if h : i < 143643 then checkRangeFast_sound ch2B_node_chk_265 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_266 (by omega) (by omega))))
            else
              if h : i < 147800 then
                (if h : i < 145946 then (if h : i < 145019 then checkRangeFast_sound ch2B_node_chk_267 (by omega) (by omega) else (if h : i < 145467 then checkRangeFast_sound ch2B_node_chk_268 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_269 (by omega) (by omega))) else (if h : i < 146873 then (if h : i < 146396 then checkRangeFast_sound ch2B_node_chk_270 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_271 (by omega) (by omega)) else (if h : i < 147356 then checkRangeFast_sound ch2B_node_chk_272 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_273 (by omega) (by omega))))
              else
                (if h : i < 149208 then (if h : i < 148281 then checkRangeFast_sound ch2B_node_chk_274 (by omega) (by omega) else (if h : i < 148764 then checkRangeFast_sound ch2B_node_chk_275 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_276 (by omega) (by omega))) else (if h : i < 150135 then (if h : i < 149688 then checkRangeFast_sound ch2B_node_chk_277 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_278 (by omega) (by omega)) else (if h : i < 150616 then checkRangeFast_sound ch2B_node_chk_279 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_280 (by omega) (by omega))))
        else
          if h : i < 166728 then
            if h : i < 157749 then
              if h : i < 154357 then
                (if h : i < 152468 then (if h : i < 151542 then checkRangeFast_sound ch2B_node_chk_281 (by omega) (by omega) else (if h : i < 152022 then checkRangeFast_sound ch2B_node_chk_282 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_283 (by omega) (by omega))) else (if h : i < 153397 then (if h : i < 152950 then checkRangeFast_sound ch2B_node_chk_284 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_285 (by omega) (by omega)) else (if h : i < 153877 then checkRangeFast_sound ch2B_node_chk_286 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_287 (by omega) (by omega))))
              else
                (if h : i < 155731 then (if h : i < 154804 then checkRangeFast_sound ch2B_node_chk_288 (by omega) (by omega) else (if h : i < 155285 then checkRangeFast_sound ch2B_node_chk_289 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_290 (by omega) (by omega))) else (if h : i < 156693 then (if h : i < 156212 then checkRangeFast_sound ch2B_node_chk_291 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_292 (by omega) (by omega)) else (if h : i < 157139 then checkRangeFast_sound ch2B_node_chk_293 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_294 (by omega) (by omega))))
            else
              if h : i < 163468 then
                (if h : i < 161202 then (if h : i < 159008 then checkRangeFast_sound ch2B_node_chk_295 (by omega) (by omega) else (if h : i < 160091 then checkRangeFast_sound ch2B_node_chk_296 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_297 (by omega) (by omega))) else (if h : i < 162541 then (if h : i < 161987 then checkRangeFast_sound ch2B_node_chk_298 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_299 (by omega) (by omega)) else (if h : i < 162987 then checkRangeFast_sound ch2B_node_chk_300 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_301 (by omega) (by omega))))
              else
                (if h : i < 164874 then (if h : i < 163950 then checkRangeFast_sound ch2B_node_chk_302 (by omega) (by omega) else (if h : i < 164394 then checkRangeFast_sound ch2B_node_chk_303 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_304 (by omega) (by omega))) else (if h : i < 165801 then (if h : i < 165321 then checkRangeFast_sound ch2B_node_chk_305 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_306 (by omega) (by omega)) else (if h : i < 166283 then checkRangeFast_sound ch2B_node_chk_307 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_308 (by omega) (by omega))))
          else
            if h : i < 173252 then
              if h : i < 169991 then
                (if h : i < 168137 then (if h : i < 167210 then checkRangeFast_sound ch2B_node_chk_309 (by omega) (by omega) else (if h : i < 167655 then checkRangeFast_sound ch2B_node_chk_310 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_311 (by omega) (by omega))) else (if h : i < 169064 then (if h : i < 168618 then checkRangeFast_sound ch2B_node_chk_312 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_313 (by omega) (by omega)) else (if h : i < 169544 then checkRangeFast_sound ch2B_node_chk_314 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_315 (by omega) (by omega))))
              else
                (if h : i < 171398 then (if h : i < 170472 then checkRangeFast_sound ch2B_node_chk_316 (by omega) (by omega) else (if h : i < 170954 then checkRangeFast_sound ch2B_node_chk_317 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_318 (by omega) (by omega))) else (if h : i < 172324 then (if h : i < 171879 then checkRangeFast_sound ch2B_node_chk_319 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_320 (by omega) (by omega)) else (if h : i < 172804 then checkRangeFast_sound ch2B_node_chk_321 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_322 (by omega) (by omega))))
            else
              if h : i < 178756 then
                (if h : i < 174657 then (if h : i < 173730 then checkRangeFast_sound ch2B_node_chk_323 (by omega) (by omega) else (if h : i < 174213 then checkRangeFast_sound ch2B_node_chk_324 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_325 (by omega) (by omega))) else (if h : i < 176703 then (if h : i < 175285 then checkRangeFast_sound ch2B_node_chk_326 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_327 (by omega) (by omega)) else (if h : i < 177642 then checkRangeFast_sound ch2B_node_chk_328 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_329 (by omega) (by omega))))
              else
                (if h : i < 180504 then (if h : i < 179515 then checkRangeFast_sound ch2B_node_chk_330 (by omega) (by omega) else (if h : i < 180058 then checkRangeFast_sound ch2B_node_chk_331 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_332 (by omega) (by omega))) else (if h : i < 181467 then (if h : i < 180985 then checkRangeFast_sound ch2B_node_chk_333 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_334 (by omega) (by omega)) else (if h : i < 181912 then checkRangeFast_sound ch2B_node_chk_335 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_336 (by omega) (by omega))))
      else
        if h : i < 212733 then
          if h : i < 198025 then
            if h : i < 188915 then
              if h : i < 185653 then
                (if h : i < 183800 then (if h : i < 182841 then checkRangeFast_sound ch2B_node_chk_337 (by omega) (by omega) else (if h : i < 183320 then checkRangeFast_sound ch2B_node_chk_338 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_339 (by omega) (by omega))) else (if h : i < 184726 then (if h : i < 184247 then checkRangeFast_sound ch2B_node_chk_340 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_341 (by omega) (by omega)) else (if h : i < 185176 then checkRangeFast_sound ch2B_node_chk_342 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_343 (by omega) (by omega))))
              else
                (if h : i < 187063 then (if h : i < 186136 then checkRangeFast_sound ch2B_node_chk_344 (by omega) (by omega) else (if h : i < 186580 then checkRangeFast_sound ch2B_node_chk_345 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_346 (by omega) (by omega))) else (if h : i < 187988 then (if h : i < 187507 then checkRangeFast_sound ch2B_node_chk_347 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_348 (by omega) (by omega)) else (if h : i < 188471 then checkRangeFast_sound ch2B_node_chk_349 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_350 (by omega) (by omega))))
            else
              if h : i < 192174 then
                (if h : i < 190321 then (if h : i < 189395 then checkRangeFast_sound ch2B_node_chk_351 (by omega) (by omega) else (if h : i < 189841 then checkRangeFast_sound ch2B_node_chk_352 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_353 (by omega) (by omega))) else (if h : i < 191247 then (if h : i < 190770 then checkRangeFast_sound ch2B_node_chk_354 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_355 (by omega) (by omega)) else (if h : i < 191727 then checkRangeFast_sound ch2B_node_chk_356 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_357 (by omega) (by omega))))
              else
                (if h : i < 195165 then (if h : i < 192816 then checkRangeFast_sound ch2B_node_chk_358 (by omega) (by omega) else (if h : i < 194389 then checkRangeFast_sound ch2B_node_chk_359 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_360 (by omega) (by omega))) else (if h : i < 197058 then (if h : i < 196274 then checkRangeFast_sound ch2B_node_chk_361 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_362 (by omega) (by omega)) else (if h : i < 197577 then checkRangeFast_sound ch2B_node_chk_363 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_364 (by omega) (by omega))))
          else
            if h : i < 204573 then
              if h : i < 201315 then
                (if h : i < 199429 then (if h : i < 198503 then checkRangeFast_sound ch2B_node_chk_365 (by omega) (by omega) else (if h : i < 198984 then checkRangeFast_sound ch2B_node_chk_366 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_367 (by omega) (by omega))) else (if h : i < 200395 then (if h : i < 199910 then checkRangeFast_sound ch2B_node_chk_368 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_369 (by omega) (by omega)) else (if h : i < 200835 then checkRangeFast_sound ch2B_node_chk_370 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_371 (by omega) (by omega))))
              else
                (if h : i < 202697 then (if h : i < 201761 then checkRangeFast_sound ch2B_node_chk_372 (by omega) (by omega) else (if h : i < 202241 then checkRangeFast_sound ch2B_node_chk_373 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_374 (by omega) (by omega))) else (if h : i < 203648 then (if h : i < 203167 then checkRangeFast_sound ch2B_node_chk_375 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_376 (by omega) (by omega)) else (if h : i < 204093 then checkRangeFast_sound ch2B_node_chk_377 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_378 (by omega) (by omega))))
            else
              if h : i < 207838 then
                (if h : i < 205983 then (if h : i < 205020 then checkRangeFast_sound ch2B_node_chk_379 (by omega) (by omega) else (if h : i < 205502 then checkRangeFast_sound ch2B_node_chk_380 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_381 (by omega) (by omega))) else (if h : i < 206911 then (if h : i < 206430 then checkRangeFast_sound ch2B_node_chk_382 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_383 (by omega) (by omega)) else (if h : i < 207357 then checkRangeFast_sound ch2B_node_chk_384 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_385 (by omega) (by omega))))
              else
                (if h : i < 209244 then (if h : i < 208319 then checkRangeFast_sound ch2B_node_chk_386 (by omega) (by omega) else (if h : i < 208764 then checkRangeFast_sound ch2B_node_chk_387 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_388 (by omega) (by omega))) else (if h : i < 210344 then (if h : i < 209689 then checkRangeFast_sound ch2B_node_chk_389 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_390 (by omega) (by omega)) else (if h : i < 211914 then checkRangeFast_sound ch2B_node_chk_391 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_392 (by omega) (by omega))))
        else
          if h : i < 226753 then
            if h : i < 220237 then
              if h : i < 216941 then
                (if h : i < 215089 then (if h : i < 213827 then checkRangeFast_sound ch2B_node_chk_393 (by omega) (by omega) else (if h : i < 214609 then checkRangeFast_sound ch2B_node_chk_394 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_395 (by omega) (by omega))) else (if h : i < 216015 then (if h : i < 215561 then checkRangeFast_sound ch2B_node_chk_396 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_397 (by omega) (by omega)) else (if h : i < 216495 then checkRangeFast_sound ch2B_node_chk_398 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_399 (by omega) (by omega))))
              else
                (if h : i < 218348 then (if h : i < 217421 then checkRangeFast_sound ch2B_node_chk_400 (by omega) (by omega) else (if h : i < 217903 then checkRangeFast_sound ch2B_node_chk_401 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_402 (by omega) (by omega))) else (if h : i < 219275 then (if h : i < 218828 then checkRangeFast_sound ch2B_node_chk_403 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_404 (by omega) (by omega)) else (if h : i < 219756 then checkRangeFast_sound ch2B_node_chk_405 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_406 (by omega) (by omega))))
            else
              if h : i < 223496 then
                (if h : i < 221610 then (if h : i < 220683 then checkRangeFast_sound ch2B_node_chk_407 (by omega) (by omega) else (if h : i < 221163 then checkRangeFast_sound ch2B_node_chk_408 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_409 (by omega) (by omega))) else (if h : i < 222538 then (if h : i < 222088 then checkRangeFast_sound ch2B_node_chk_410 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_411 (by omega) (by omega)) else (if h : i < 223014 then checkRangeFast_sound ch2B_node_chk_412 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_413 (by omega) (by omega))))
              else
                (if h : i < 224867 then (if h : i < 223941 then checkRangeFast_sound ch2B_node_chk_414 (by omega) (by omega) else (if h : i < 224421 then checkRangeFast_sound ch2B_node_chk_415 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_416 (by omega) (by omega))) else (if h : i < 225828 then (if h : i < 225347 then checkRangeFast_sound ch2B_node_chk_417 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_418 (by omega) (by omega)) else (if h : i < 226273 then checkRangeFast_sound ch2B_node_chk_419 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_420 (by omega) (by omega))))
          else
            if h : i < 235861 then
              if h : i < 232601 then
                (if h : i < 229464 then (if h : i < 227199 then checkRangeFast_sound ch2B_node_chk_421 (by omega) (by omega) else (if h : i < 227866 then checkRangeFast_sound ch2B_node_chk_422 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_423 (by omega) (by omega))) else (if h : i < 231336 then (if h : i < 230339 then checkRangeFast_sound ch2B_node_chk_424 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_425 (by omega) (by omega)) else (if h : i < 232120 then checkRangeFast_sound ch2B_node_chk_426 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_427 (by omega) (by omega))))
              else
                (if h : i < 234008 then (if h : i < 233082 then checkRangeFast_sound ch2B_node_chk_428 (by omega) (by omega) else (if h : i < 233528 then checkRangeFast_sound ch2B_node_chk_429 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_430 (by omega) (by omega))) else (if h : i < 234934 then (if h : i < 234455 then checkRangeFast_sound ch2B_node_chk_431 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_432 (by omega) (by omega)) else (if h : i < 235417 then checkRangeFast_sound ch2B_node_chk_433 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_434 (by omega) (by omega))))
            else
              if h : i < 239122 then
                (if h : i < 237268 then (if h : i < 236344 then checkRangeFast_sound ch2B_node_chk_435 (by omega) (by omega) else (if h : i < 236787 then checkRangeFast_sound ch2B_node_chk_436 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_437 (by omega) (by omega))) else (if h : i < 238195 then (if h : i < 237751 then checkRangeFast_sound ch2B_node_chk_438 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_439 (by omega) (by omega)) else (if h : i < 238675 then checkRangeFast_sound ch2B_node_chk_440 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_441 (by omega) (by omega))))
              else
                (if h : i < 241009 then (if h : i < 240054 then (if h : i < 239603 then checkRangeFast_sound ch2B_node_chk_442 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_443 (by omega) (by omega)) else (if h : i < 240529 then checkRangeFast_sound ch2B_node_chk_444 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_445 (by omega) (by omega))) else (if h : i < 241937 then (if h : i < 241455 then checkRangeFast_sound ch2B_node_chk_446 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_447 (by omega) (by omega)) else (if h : i < 242384 then checkRangeFast_sound ch2B_node_chk_448 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_449 (by omega) (by omega))))
  else
    if h : i < 521756 then
      if h : i < 350972 then
        if h : i < 287212 then
          if h : i < 258639 then
            if h : i < 252087 then
              if h : i < 248320 then
                (if h : i < 244271 then (if h : i < 243344 then checkRangeFast_sound ch2B_node_chk_450 (by omega) (by omega) else (if h : i < 243790 then checkRangeFast_sound ch2B_node_chk_451 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_452 (by omega) (by omega))) else (if h : i < 245338 then (if h : i < 244716 then checkRangeFast_sound ch2B_node_chk_453 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_454 (by omega) (by omega)) else (if h : i < 246545 then checkRangeFast_sound ch2B_node_chk_455 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_456 (by omega) (by omega))))
              else
                (if h : i < 250233 then (if h : i < 249082 then checkRangeFast_sound ch2B_node_chk_457 (by omega) (by omega) else (if h : i < 249788 then checkRangeFast_sound ch2B_node_chk_458 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_459 (by omega) (by omega))) else (if h : i < 251160 then (if h : i < 250714 then checkRangeFast_sound ch2B_node_chk_460 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_461 (by omega) (by omega)) else (if h : i < 251642 then checkRangeFast_sound ch2B_node_chk_462 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_463 (by omega) (by omega))))
            else
              if h : i < 255382 then
                (if h : i < 253495 then (if h : i < 252569 then checkRangeFast_sound ch2B_node_chk_464 (by omega) (by omega) else (if h : i < 253049 then checkRangeFast_sound ch2B_node_chk_465 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_466 (by omega) (by omega))) else (if h : i < 254456 then (if h : i < 253975 then checkRangeFast_sound ch2B_node_chk_467 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_468 (by omega) (by omega)) else (if h : i < 254901 then checkRangeFast_sound ch2B_node_chk_469 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_470 (by omega) (by omega))))
              else
                (if h : i < 256755 then (if h : i < 255826 then checkRangeFast_sound ch2B_node_chk_471 (by omega) (by omega) else (if h : i < 256307 then checkRangeFast_sound ch2B_node_chk_472 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_473 (by omega) (by omega))) else (if h : i < 257712 then (if h : i < 257233 then checkRangeFast_sound ch2B_node_chk_474 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_475 (by omega) (by omega)) else (if h : i < 258159 then checkRangeFast_sound ch2B_node_chk_476 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_477 (by omega) (by omega))))
          else
            if h : i < 268952 then
              if h : i < 261898 then
                (if h : i < 260045 then (if h : i < 259089 then checkRangeFast_sound ch2B_node_chk_478 (by omega) (by omega) else (if h : i < 259564 then checkRangeFast_sound ch2B_node_chk_479 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_480 (by omega) (by omega))) else (if h : i < 260971 then (if h : i < 260491 then checkRangeFast_sound ch2B_node_chk_481 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_482 (by omega) (by omega)) else (if h : i < 261417 then checkRangeFast_sound ch2B_node_chk_483 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_484 (by omega) (by omega))))
              else
                (if h : i < 264800 then (if h : i < 262422 then checkRangeFast_sound ch2B_node_chk_485 (by omega) (by omega) else (if h : i < 263106 then checkRangeFast_sound ch2B_node_chk_486 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_487 (by omega) (by omega))) else (if h : i < 267226 then (if h : i < 265920 then checkRangeFast_sound ch2B_node_chk_488 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_489 (by omega) (by omega)) else (if h : i < 268006 then checkRangeFast_sound ch2B_node_chk_490 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_491 (by omega) (by omega))))
            else
              if h : i < 279743 then
                (if h : i < 271653 then (if h : i < 269797 then checkRangeFast_sound ch2B_node_chk_492 (by omega) (by omega) else (if h : i < 270782 then checkRangeFast_sound ch2B_node_chk_493 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_494 (by omega) (by omega))) else (if h : i < 274346 then (if h : i < 272314 then checkRangeFast_sound ch2B_node_chk_495 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_496 (by omega) (by omega)) else (if h : i < 277343 then checkRangeFast_sound ch2B_node_chk_497 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_498 (by omega) (by omega))))
              else
                (if h : i < 283290 then (if h : i < 280478 then checkRangeFast_sound ch2B_node_chk_499 (by omega) (by omega) else (if h : i < 282148 then checkRangeFast_sound ch2B_node_chk_500 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_501 (by omega) (by omega))) else (if h : i < 285087 then (if h : i < 284380 then checkRangeFast_sound ch2B_node_chk_502 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_503 (by omega) (by omega)) else (if h : i < 286373 then checkRangeFast_sound ch2B_node_chk_504 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_505 (by omega) (by omega))))
        else
          if h : i < 318427 then
            if h : i < 305525 then
              if h : i < 297848 then
                (if h : i < 289711 then (if h : i < 288023 then checkRangeFast_sound ch2B_node_chk_506 (by omega) (by omega) else (if h : i < 288940 then checkRangeFast_sound ch2B_node_chk_507 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_508 (by omega) (by omega))) else (if h : i < 294332 then (if h : i < 291496 then checkRangeFast_sound ch2B_node_chk_509 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_510 (by omega) (by omega)) else (if h : i < 296732 then checkRangeFast_sound ch2B_node_chk_511 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_512 (by omega) (by omega))))
              else
                (if h : i < 302370 then (if h : i < 298667 then checkRangeFast_sound ch2B_node_chk_513 (by omega) (by omega) else (if h : i < 300719 then checkRangeFast_sound ch2B_node_chk_514 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_515 (by omega) (by omega))) else (if h : i < 303948 then (if h : i < 303176 then checkRangeFast_sound ch2B_node_chk_516 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_517 (by omega) (by omega)) else (if h : i < 304718 then checkRangeFast_sound ch2B_node_chk_518 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_519 (by omega) (by omega))))
            else
              if h : i < 312506 then
                (if h : i < 307836 then (if h : i < 306297 then checkRangeFast_sound ch2B_node_chk_520 (by omega) (by omega) else (if h : i < 307066 then checkRangeFast_sound ch2B_node_chk_521 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_522 (by omega) (by omega))) else (if h : i < 309838 then (if h : i < 308645 then checkRangeFast_sound ch2B_node_chk_523 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_524 (by omega) (by omega)) else (if h : i < 310957 then checkRangeFast_sound ch2B_node_chk_525 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_526 (by omega) (by omega))))
              else
                (if h : i < 316193 then (if h : i < 314610 then checkRangeFast_sound ch2B_node_chk_527 (by omega) (by omega) else (if h : i < 315708 then checkRangeFast_sound ch2B_node_chk_528 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_529 (by omega) (by omega))) else (if h : i < 317174 then (if h : i < 316699 then checkRangeFast_sound ch2B_node_chk_530 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_531 (by omega) (by omega)) else (if h : i < 317630 then checkRangeFast_sound ch2B_node_chk_532 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_533 (by omega) (by omega))))
          else
            if h : i < 334491 then
              if h : i < 324330 then
                (if h : i < 320529 then (if h : i < 318878 then checkRangeFast_sound ch2B_node_chk_534 (by omega) (by omega) else (if h : i < 319721 then checkRangeFast_sound ch2B_node_chk_535 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_536 (by omega) (by omega))) else (if h : i < 322293 then (if h : i < 321448 then checkRangeFast_sound ch2B_node_chk_537 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_538 (by omega) (by omega)) else (if h : i < 323459 then checkRangeFast_sound ch2B_node_chk_539 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_540 (by omega) (by omega))))
              else
                (if h : i < 330943 then (if h : i < 324949 then checkRangeFast_sound ch2B_node_chk_541 (by omega) (by omega) else (if h : i < 327946 then checkRangeFast_sound ch2B_node_chk_542 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_543 (by omega) (by omega))) else (if h : i < 333470 then (if h : i < 332592 then checkRangeFast_sound ch2B_node_chk_544 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_545 (by omega) (by omega)) else (if h : i < 334015 then checkRangeFast_sound ch2B_node_chk_546 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_547 (by omega) (by omega))))
            else
              if h : i < 339505 then
                (if h : i < 336186 then (if h : i < 334935 then checkRangeFast_sound ch2B_node_chk_548 (by omega) (by omega) else (if h : i < 335741 then checkRangeFast_sound ch2B_node_chk_549 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_550 (by omega) (by omega))) else (if h : i < 337482 then (if h : i < 336814 then checkRangeFast_sound ch2B_node_chk_551 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_552 (by omega) (by omega)) else (if h : i < 338382 then checkRangeFast_sound ch2B_node_chk_553 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_554 (by omega) (by omega))))
              else
                (if h : i < 342106 then (if h : i < 340414 then checkRangeFast_sound ch2B_node_chk_555 (by omega) (by omega) else (if h : i < 341337 then checkRangeFast_sound ch2B_node_chk_556 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_557 (by omega) (by omega))) else (if h : i < 347270 then (if h : i < 344273 then checkRangeFast_sound ch2B_node_chk_558 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_559 (by omega) (by omega)) else (if h : i < 349822 then checkRangeFast_sound ch2B_node_chk_560 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_561 (by omega) (by omega))))
      else
        if h : i < 427905 then
          if h : i < 389881 then
            if h : i < 369067 then
              if h : i < 357238 then
                (if h : i < 353527 then (if h : i < 352001 then checkRangeFast_sound ch2B_node_chk_562 (by omega) (by omega) else (if h : i < 353085 then checkRangeFast_sound ch2B_node_chk_563 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_564 (by omega) (by omega))) else (if h : i < 355455 then (if h : i < 354667 then checkRangeFast_sound ch2B_node_chk_565 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_566 (by omega) (by omega)) else (if h : i < 356394 then checkRangeFast_sound ch2B_node_chk_567 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_568 (by omega) (by omega))))
              else
                (if h : i < 359755 then (if h : i < 358231 then checkRangeFast_sound ch2B_node_chk_569 (by omega) (by omega) else (if h : i < 359102 then checkRangeFast_sound ch2B_node_chk_570 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_571 (by omega) (by omega))) else (if h : i < 365717 then (if h : i < 362720 then checkRangeFast_sound ch2B_node_chk_572 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_573 (by omega) (by omega)) else (if h : i < 367582 then checkRangeFast_sound ch2B_node_chk_574 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_575 (by omega) (by omega))))
            else
              if h : i < 377013 then
                (if h : i < 373194 then (if h : i < 370890 then checkRangeFast_sound ch2B_node_chk_576 (by omega) (by omega) else (if h : i < 372386 then checkRangeFast_sound ch2B_node_chk_577 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_578 (by omega) (by omega))) else (if h : i < 375323 then (if h : i < 374116 then checkRangeFast_sound ch2B_node_chk_579 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_580 (by omega) (by omega)) else (if h : i < 376242 then checkRangeFast_sound ch2B_node_chk_581 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_582 (by omega) (by omega))))
              else
                (if h : i < 383245 then (if h : i < 378170 then checkRangeFast_sound ch2B_node_chk_583 (by omega) (by omega) else (if h : i < 380845 then checkRangeFast_sound ch2B_node_chk_584 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_585 (by omega) (by omega))) else (if h : i < 386599 then (if h : i < 385080 then checkRangeFast_sound ch2B_node_chk_586 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_587 (by omega) (by omega)) else (if h : i < 388422 then checkRangeFast_sound ch2B_node_chk_588 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_589 (by omega) (by omega))))
          else
            if h : i < 409123 then
              if h : i < 398390 then
                (if h : i < 392817 then (if h : i < 390691 then checkRangeFast_sound ch2B_node_chk_590 (by omega) (by omega) else (if h : i < 391615 then checkRangeFast_sound ch2B_node_chk_591 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_592 (by omega) (by omega))) else (if h : i < 394508 then (if h : i < 393739 then checkRangeFast_sound ch2B_node_chk_593 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_594 (by omega) (by omega)) else (if h : i < 395715 then checkRangeFast_sound ch2B_node_chk_595 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_596 (by omega) (by omega))))
              else
                (if h : i < 404142 then (if h : i < 400790 then checkRangeFast_sound ch2B_node_chk_597 (by omega) (by omega) else (if h : i < 402581 then checkRangeFast_sound ch2B_node_chk_598 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_599 (by omega) (by omega))) else (if h : i < 407377 then (if h : i < 405964 then checkRangeFast_sound ch2B_node_chk_600 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_601 (by omega) (by omega)) else (if h : i < 408188 then checkRangeFast_sound ch2B_node_chk_602 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_603 (by omega) (by omega))))
            else
              if h : i < 420078 then
                (if h : i < 412003 then (if h : i < 410313 then checkRangeFast_sound ch2B_node_chk_604 (by omega) (by omega) else (if h : i < 411234 then checkRangeFast_sound ch2B_node_chk_605 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_606 (by omega) (by omega))) else (if h : i < 415920 then (if h : i < 413246 then checkRangeFast_sound ch2B_node_chk_607 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_608 (by omega) (by omega)) else (if h : i < 418319 then checkRangeFast_sound ch2B_node_chk_609 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_610 (by omega) (by omega))))
              else
                (if h : i < 424163 then (if h : i < 422035 then checkRangeFast_sound ch2B_node_chk_611 (by omega) (by omega) else (if h : i < 423139 then checkRangeFast_sound ch2B_node_chk_612 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_613 (by omega) (by omega))) else (if h : i < 426160 then (if h : i < 424974 then checkRangeFast_sound ch2B_node_chk_614 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_615 (by omega) (by omega)) else (if h : i < 427097 then checkRangeFast_sound ch2B_node_chk_616 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_617 (by omega) (by omega))))
        else
          if h : i < 477791 then
            if h : i < 455104 then
              if h : i < 440501 then
                (if h : i < 432045 then (if h : i < 428826 then checkRangeFast_sound ch2B_node_chk_618 (by omega) (by omega) else (if h : i < 429596 then checkRangeFast_sound ch2B_node_chk_619 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_620 (by omega) (by omega))) else (if h : i < 437334 then (if h : i < 435041 then checkRangeFast_sound ch2B_node_chk_621 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_622 (by omega) (by omega)) else (if h : i < 438125 then checkRangeFast_sound ch2B_node_chk_623 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_624 (by omega) (by omega))))
              else
                (if h : i < 446653 then (if h : i < 442788 then checkRangeFast_sound ch2B_node_chk_625 (by omega) (by omega) else (if h : i < 444624 then checkRangeFast_sound ch2B_node_chk_626 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_627 (by omega) (by omega))) else (if h : i < 451117 then (if h : i < 448412 then checkRangeFast_sound ch2B_node_chk_628 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_629 (by omega) (by omega)) else (if h : i < 453516 then checkRangeFast_sound ch2B_node_chk_630 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_631 (by omega) (by omega))))
            else
              if h : i < 464161 then
                (if h : i < 460424 then (if h : i < 457498 then checkRangeFast_sound ch2B_node_chk_632 (by omega) (by omega) else (if h : i < 459616 then checkRangeFast_sound ch2B_node_chk_633 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_634 (by omega) (by omega))) else (if h : i < 462188 then (if h : i < 461343 then checkRangeFast_sound ch2B_node_chk_635 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_636 (by omega) (by omega)) else (if h : i < 463291 then checkRangeFast_sound ch2B_node_chk_637 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_638 (by omega) (by omega))))
              else
                (if h : i < 470771 then (if h : i < 464779 then checkRangeFast_sound ch2B_node_chk_639 (by omega) (by omega) else (if h : i < 467775 then checkRangeFast_sound ch2B_node_chk_640 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_641 (by omega) (by omega))) else (if h : i < 474761 then (if h : i < 472540 then checkRangeFast_sound ch2B_node_chk_642 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_643 (by omega) (by omega)) else (if h : i < 477072 then checkRangeFast_sound ch2B_node_chk_644 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_645 (by omega) (by omega))))
          else
            if h : i < 497906 then
              if h : i < 488040 then
                (if h : i < 480555 then (if h : i < 478797 then checkRangeFast_sound ch2B_node_chk_646 (by omega) (by omega) else (if h : i < 479641 then checkRangeFast_sound ch2B_node_chk_647 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_648 (by omega) (by omega))) else (if h : i < 482142 then (if h : i < 481425 then checkRangeFast_sound ch2B_node_chk_649 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_650 (by omega) (by omega)) else (if h : i < 485044 then checkRangeFast_sound ch2B_node_chk_651 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_652 (by omega) (by omega))))
              else
                (if h : i < 494430 then (if h : i < 489978 then checkRangeFast_sound ch2B_node_chk_653 (by omega) (by omega) else (if h : i < 492026 then checkRangeFast_sound ch2B_node_chk_654 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_655 (by omega) (by omega))) else (if h : i < 496252 then (if h : i < 495048 then checkRangeFast_sound ch2B_node_chk_656 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_657 (by omega) (by omega)) else (if h : i < 497096 then checkRangeFast_sound ch2B_node_chk_658 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_659 (by omega) (by omega))))
            else
              if h : i < 509582 then
                (if h : i < 502311 then (if h : i < 498826 then checkRangeFast_sound ch2B_node_chk_660 (by omega) (by omega) else (if h : i < 499594 then checkRangeFast_sound ch2B_node_chk_661 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_662 (by omega) (by omega))) else (if h : i < 507359 then (if h : i < 505307 then checkRangeFast_sound ch2B_node_chk_663 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_664 (by omega) (by omega)) else (if h : i < 508689 then checkRangeFast_sound ch2B_node_chk_665 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_666 (by omega) (by omega))))
              else
                (if h : i < 513720 then (if h : i < 511016 then (if h : i < 510572 then checkRangeFast_sound ch2B_node_chk_667 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_668 (by omega) (by omega)) else (if h : i < 512154 then checkRangeFast_sound ch2B_node_chk_669 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_670 (by omega) (by omega))) else (if h : i < 516285 then (if h : i < 514861 then checkRangeFast_sound ch2B_node_chk_671 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_672 (by omega) (by omega)) else (if h : i < 518760 then checkRangeFast_sound ch2B_node_chk_673 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_674 (by omega) (by omega))))
    else
      if h : i < 796876 then
        if h : i < 651943 then
          if h : i < 580620 then
            if h : i < 548074 then
              if h : i < 535358 then
                (if h : i < 526877 then (if h : i < 524654 then checkRangeFast_sound ch2B_node_chk_675 (by omega) (by omega) else (if h : i < 525684 then checkRangeFast_sound ch2B_node_chk_676 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_677 (by omega) (by omega))) else (if h : i < 529963 then (if h : i < 528256 then checkRangeFast_sound ch2B_node_chk_678 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_679 (by omega) (by omega)) else (if h : i < 532959 then checkRangeFast_sound ch2B_node_chk_680 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_681 (by omega) (by omega))))
              else
                (if h : i < 542930 then (if h : i < 538354 then checkRangeFast_sound ch2B_node_chk_682 (by omega) (by omega) else (if h : i < 541350 then checkRangeFast_sound ch2B_node_chk_683 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_684 (by omega) (by omega))) else (if h : i < 545730 then (if h : i < 544623 then checkRangeFast_sound ch2B_node_chk_685 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_686 (by omega) (by omega)) else (if h : i < 547035 then checkRangeFast_sound ch2B_node_chk_687 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_688 (by omega) (by omega))))
            else
              if h : i < 563028 then
                (if h : i < 553127 then (if h : i < 549514 then checkRangeFast_sound ch2B_node_chk_689 (by omega) (by omega) else (if h : i < 551012 then checkRangeFast_sound ch2B_node_chk_690 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_691 (by omega) (by omega))) else (if h : i < 559119 then (if h : i < 556123 then checkRangeFast_sound ch2B_node_chk_692 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_693 (by omega) (by omega)) else (if h : i < 560914 then checkRangeFast_sound ch2B_node_chk_694 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_695 (by omega) (by omega))))
              else
                (if h : i < 570973 then (if h : i < 565572 then checkRangeFast_sound ch2B_node_chk_696 (by omega) (by omega) else (if h : i < 568451 then checkRangeFast_sound ch2B_node_chk_697 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_698 (by omega) (by omega))) else (if h : i < 576965 then (if h : i < 573969 then checkRangeFast_sound ch2B_node_chk_699 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_700 (by omega) (by omega)) else (if h : i < 578760 then checkRangeFast_sound ch2B_node_chk_701 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_702 (by omega) (by omega))))
          else
            if h : i < 616284 then
              if h : i < 598430 then
                (if h : i < 588814 then (if h : i < 583418 then checkRangeFast_sound ch2B_node_chk_703 (by omega) (by omega) else (if h : i < 585992 then checkRangeFast_sound ch2B_node_chk_704 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_705 (by omega) (by omega))) else (if h : i < 594647 then (if h : i < 591810 then checkRangeFast_sound ch2B_node_chk_706 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_707 (by omega) (by omega)) else (if h : i < 596608 then checkRangeFast_sound ch2B_node_chk_708 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_709 (by omega) (by omega))))
              else
                (if h : i < 606660 then (if h : i < 601265 then checkRangeFast_sound ch2B_node_chk_710 (by omega) (by omega) else (if h : i < 603664 then checkRangeFast_sound ch2B_node_chk_711 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_712 (by omega) (by omega))) else (if h : i < 612216 then (if h : i < 609656 then checkRangeFast_sound ch2B_node_chk_713 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_714 (by omega) (by omega)) else (if h : i < 614204 then checkRangeFast_sound ch2B_node_chk_715 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_716 (by omega) (by omega))))
            else
              if h : i < 634121 then
                (if h : i < 624511 then (if h : i < 619118 then checkRangeFast_sound ch2B_node_chk_717 (by omega) (by omega) else (if h : i < 621516 then checkRangeFast_sound ch2B_node_chk_718 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_719 (by omega) (by omega))) else (if h : i < 629789 then (if h : i < 627506 then checkRangeFast_sound ch2B_node_chk_720 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_721 (by omega) (by omega)) else (if h : i < 631792 then checkRangeFast_sound ch2B_node_chk_722 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_723 (by omega) (by omega))))
              else
                (if h : i < 642348 then (if h : i < 636955 then checkRangeFast_sound ch2B_node_chk_724 (by omega) (by omega) else (if h : i < 639353 then checkRangeFast_sound ch2B_node_chk_725 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_726 (by omega) (by omega))) else (if h : i < 647361 then (if h : i < 645343 then checkRangeFast_sound ch2B_node_chk_727 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_728 (by omega) (by omega)) else (if h : i < 649556 then checkRangeFast_sound ch2B_node_chk_729 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_730 (by omega) (by omega))))
        else
          if h : i < 723135 then
            if h : i < 687470 then
              if h : i < 669638 then
                (if h : i < 660194 then (if h : i < 654801 then checkRangeFast_sound ch2B_node_chk_731 (by omega) (by omega) else (if h : i < 657199 then checkRangeFast_sound ch2B_node_chk_732 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_733 (by omega) (by omega))) else (if h : i < 664983 then (if h : i < 663189 then checkRangeFast_sound ch2B_node_chk_734 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_735 (by omega) (by omega)) else (if h : i < 667396 then checkRangeFast_sound ch2B_node_chk_736 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_737 (by omega) (by omega))))
              else
                (if h : i < 678026 then (if h : i < 672633 then checkRangeFast_sound ch2B_node_chk_738 (by omega) (by omega) else (if h : i < 675031 then checkRangeFast_sound ch2B_node_chk_739 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_740 (by omega) (by omega))) else (if h : i < 682815 then (if h : i < 681021 then checkRangeFast_sound ch2B_node_chk_741 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_742 (by omega) (by omega)) else (if h : i < 685228 then checkRangeFast_sound ch2B_node_chk_743 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_744 (by omega) (by omega))))
            else
              if h : i < 705303 then
                (if h : i < 695858 then (if h : i < 690465 then checkRangeFast_sound ch2B_node_chk_745 (by omega) (by omega) else (if h : i < 692863 then checkRangeFast_sound ch2B_node_chk_746 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_747 (by omega) (by omega))) else (if h : i < 700647 then (if h : i < 698853 then checkRangeFast_sound ch2B_node_chk_748 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_749 (by omega) (by omega)) else (if h : i < 702906 then checkRangeFast_sound ch2B_node_chk_750 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_751 (by omega) (by omega))))
              else
                (if h : i < 713691 then (if h : i < 708298 then checkRangeFast_sound ch2B_node_chk_752 (by omega) (by omega) else (if h : i < 710696 then checkRangeFast_sound ch2B_node_chk_753 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_754 (by omega) (by omega))) else (if h : i < 718480 then (if h : i < 716686 then checkRangeFast_sound ch2B_node_chk_755 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_756 (by omega) (by omega)) else (if h : i < 720460 then checkRangeFast_sound ch2B_node_chk_757 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_758 (by omega) (by omega))))
          else
            if h : i < 758808 then
              if h : i < 740973 then
                (if h : i < 731529 then (if h : i < 725870 then checkRangeFast_sound ch2B_node_chk_759 (by omega) (by omega) else (if h : i < 728534 then checkRangeFast_sound ch2B_node_chk_760 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_761 (by omega) (by omega))) else (if h : i < 736318 then (if h : i < 734502 then checkRangeFast_sound ch2B_node_chk_762 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_763 (by omega) (by omega)) else (if h : i < 738139 then checkRangeFast_sound ch2B_node_chk_764 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_765 (by omega) (by omega))))
              else
                (if h : i < 749363 then (if h : i < 743422 then checkRangeFast_sound ch2B_node_chk_766 (by omega) (by omega) else (if h : i < 746368 then checkRangeFast_sound ch2B_node_chk_767 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_768 (by omega) (by omega))) else (if h : i < 754035 then (if h : i < 752073 then checkRangeFast_sound ch2B_node_chk_769 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_770 (by omega) (by omega)) else (if h : i < 755974 then checkRangeFast_sound ch2B_node_chk_771 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_772 (by omega) (by omega))))
            else
              if h : i < 776640 then
                (if h : i < 767196 then (if h : i < 761206 then checkRangeFast_sound ch2B_node_chk_773 (by omega) (by omega) else (if h : i < 764201 then checkRangeFast_sound ch2B_node_chk_774 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_775 (by omega) (by omega))) else (if h : i < 771615 then (if h : i < 769642 then checkRangeFast_sound ch2B_node_chk_776 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_777 (by omega) (by omega)) else (if h : i < 773806 then checkRangeFast_sound ch2B_node_chk_778 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_779 (by omega) (by omega))))
              else
                (if h : i < 787213 then (if h : i < 782033 then (if h : i < 779038 then checkRangeFast_sound ch2B_node_chk_780 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_781 (by omega) (by omega)) else (if h : i < 785028 then checkRangeFast_sound ch2B_node_chk_782 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_783 (by omega) (by omega))) else (if h : i < 791644 then (if h : i < 789241 then checkRangeFast_sound ch2B_node_chk_784 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_785 (by omega) (by omega)) else (if h : i < 794478 then checkRangeFast_sound ch2B_node_chk_786 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_787 (by omega) (by omega))))
      else
        if h : i < 938353 then
          if h : i < 868225 then
            if h : i < 832546 then
              if h : i < 814714 then
                (if h : i < 804782 then (if h : i < 799871 then checkRangeFast_sound ch2B_node_chk_788 (by omega) (by omega) else (if h : i < 802866 then checkRangeFast_sound ch2B_node_chk_789 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_790 (by omega) (by omega))) else (if h : i < 809349 then (if h : i < 807079 then checkRangeFast_sound ch2B_node_chk_791 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_792 (by omega) (by omega)) else (if h : i < 812316 then checkRangeFast_sound ch2B_node_chk_793 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_794 (by omega) (by omega))))
              else
                (if h : i < 822498 then (if h : i < 817709 then checkRangeFast_sound ch2B_node_chk_795 (by omega) (by omega) else (if h : i < 820704 then checkRangeFast_sound ch2B_node_chk_796 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_797 (by omega) (by omega))) else (if h : i < 827153 then (if h : i < 824911 then checkRangeFast_sound ch2B_node_chk_798 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_799 (by omega) (by omega)) else (if h : i < 830148 then checkRangeFast_sound ch2B_node_chk_800 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_801 (by omega) (by omega))))
            else
              if h : i < 850382 then
                (if h : i < 840330 then (if h : i < 835541 then checkRangeFast_sound ch2B_node_chk_802 (by omega) (by omega) else (if h : i < 838536 then checkRangeFast_sound ch2B_node_chk_803 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_804 (by omega) (by omega))) else (if h : i < 844989 then (if h : i < 842730 then checkRangeFast_sound ch2B_node_chk_805 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_806 (by omega) (by omega)) else (if h : i < 847984 then checkRangeFast_sound ch2B_node_chk_807 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_808 (by omega) (by omega))))
              else
                (if h : i < 858166 then (if h : i < 853377 then checkRangeFast_sound ch2B_node_chk_809 (by omega) (by omega) else (if h : i < 856372 then checkRangeFast_sound ch2B_node_chk_810 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_811 (by omega) (by omega))) else (if h : i < 862829 then (if h : i < 860318 then checkRangeFast_sound ch2B_node_chk_812 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_813 (by omega) (by omega)) else (if h : i < 865742 then checkRangeFast_sound ch2B_node_chk_814 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_815 (by omega) (by omega))))
          else
            if h : i < 903900 then
              if h : i < 886065 then
                (if h : i < 876009 then (if h : i < 871220 then checkRangeFast_sound ch2B_node_chk_816 (by omega) (by omega) else (if h : i < 874215 then checkRangeFast_sound ch2B_node_chk_817 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_818 (by omega) (by omega))) else (if h : i < 880666 then (if h : i < 877906 then checkRangeFast_sound ch2B_node_chk_819 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_820 (by omega) (by omega)) else (if h : i < 883282 then checkRangeFast_sound ch2B_node_chk_821 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_822 (by omega) (by omega))))
              else
                (if h : i < 893852 then (if h : i < 889060 then checkRangeFast_sound ch2B_node_chk_823 (by omega) (by omega) else (if h : i < 891930 then checkRangeFast_sound ch2B_node_chk_824 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_825 (by omega) (by omega))) else (if h : i < 898507 then (if h : i < 895673 then checkRangeFast_sound ch2B_node_chk_826 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_827 (by omega) (by omega)) else (if h : i < 900905 then checkRangeFast_sound ch2B_node_chk_828 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_829 (by omega) (by omega))))
            else
              if h : i < 921732 then
                (if h : i < 911489 then (if h : i < 906895 then checkRangeFast_sound ch2B_node_chk_830 (by omega) (by omega) else (if h : i < 909498 then checkRangeFast_sound ch2B_node_chk_831 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_832 (by omega) (by omega))) else (if h : i < 916341 then (if h : i < 913508 then checkRangeFast_sound ch2B_node_chk_833 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_834 (by omega) (by omega)) else (if h : i < 918738 then checkRangeFast_sound ch2B_node_chk_835 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_836 (by omega) (by omega))))
              else
                (if h : i < 928899 then (if h : i < 924726 then checkRangeFast_sound ch2B_node_chk_837 (by omega) (by omega) else (if h : i < 927394 then checkRangeFast_sound ch2B_node_chk_838 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_839 (by omega) (by omega))) else (if h : i < 932365 then (if h : i < 930491 then checkRangeFast_sound ch2B_node_chk_840 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_841 (by omega) (by omega)) else (if h : i < 935359 then checkRangeFast_sound ch2B_node_chk_842 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_843 (by omega) (by omega))))
        else
          if h : i < 1004905 then
            if h : i < 971594 then
              if h : i < 954978 then
                (if h : i < 945920 then (if h : i < 941347 then checkRangeFast_sound ch2B_node_chk_844 (by omega) (by omega) else (if h : i < 944341 then checkRangeFast_sound ch2B_node_chk_845 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_846 (by omega) (by omega))) else (if h : i < 948990 then (if h : i < 947728 then checkRangeFast_sound ch2B_node_chk_847 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_848 (by omega) (by omega)) else (if h : i < 951984 then checkRangeFast_sound ch2B_node_chk_849 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_850 (by omega) (by omega))))
              else
                (if h : i < 963032 then (if h : i < 957972 then checkRangeFast_sound ch2B_node_chk_851 (by omega) (by omega) else (if h : i < 960966 then checkRangeFast_sound ch2B_node_chk_852 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_853 (by omega) (by omega))) else (if h : i < 965780 then (if h : i < 964737 then checkRangeFast_sound ch2B_node_chk_854 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_855 (by omega) (by omega)) else (if h : i < 968600 then checkRangeFast_sound ch2B_node_chk_856 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_857 (by omega) (by omega))))
            else
              if h : i < 988250 then
                (if h : i < 980222 then (if h : i < 974588 then checkRangeFast_sound ch2B_node_chk_858 (by omega) (by omega) else (if h : i < 977582 then checkRangeFast_sound ch2B_node_chk_859 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_860 (by omega) (by omega))) else (if h : i < 983061 then (if h : i < 981482 then checkRangeFast_sound ch2B_node_chk_861 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_862 (by omega) (by omega)) else (if h : i < 985256 then checkRangeFast_sound ch2B_node_chk_863 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_864 (by omega) (by omega))))
              else
                (if h : i < 996906 then (if h : i < 991244 then checkRangeFast_sound ch2B_node_chk_865 (by omega) (by omega) else (if h : i < 994238 then checkRangeFast_sound ch2B_node_chk_866 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_867 (by omega) (by omega))) else (if h : i < 1000333 then (if h : i < 998563 then checkRangeFast_sound ch2B_node_chk_868 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_869 (by omega) (by omega)) else (if h : i < 1001911 then checkRangeFast_sound ch2B_node_chk_870 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_871 (by omega) (by omega))))
          else
            if h : i < 1041461 then
              if h : i < 1021560 then
                (if h : i < 1013887 then (if h : i < 1007899 then checkRangeFast_sound ch2B_node_chk_872 (by omega) (by omega) else (if h : i < 1010893 then checkRangeFast_sound ch2B_node_chk_873 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_874 (by omega) (by omega))) else (if h : i < 1017615 then (if h : i < 1015810 then checkRangeFast_sound ch2B_node_chk_875 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_876 (by omega) (by omega)) else (if h : i < 1018567 then checkRangeFast_sound ch2B_node_chk_877 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_878 (by omega) (by omega))))
              else
                (if h : i < 1030539 then (if h : i < 1024553 then checkRangeFast_sound ch2B_node_chk_879 (by omega) (by omega) else (if h : i < 1027546 then checkRangeFast_sound ch2B_node_chk_880 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_881 (by omega) (by omega))) else (if h : i < 1035475 then (if h : i < 1033209 then checkRangeFast_sound ch2B_node_chk_882 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_883 (by omega) (by omega)) else (if h : i < 1038468 then checkRangeFast_sound ch2B_node_chk_884 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_885 (by omega) (by omega))))
            else
              if h : i < 1061362 then
                (if h : i < 1050117 then (if h : i < 1044454 then checkRangeFast_sound ch2B_node_chk_886 (by omega) (by omega) else (if h : i < 1047447 then checkRangeFast_sound ch2B_node_chk_887 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_888 (by omega) (by omega))) else (if h : i < 1055376 then (if h : i < 1052544 then checkRangeFast_sound ch2B_node_chk_889 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_890 (by omega) (by omega)) else (if h : i < 1058369 then checkRangeFast_sound ch2B_node_chk_891 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_892 (by omega) (by omega))))
              else
                (if h : i < 1072284 then (if h : i < 1067025 then (if h : i < 1064355 then checkRangeFast_sound ch2B_node_chk_893 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_894 (by omega) (by omega)) else (if h : i < 1069452 then checkRangeFast_sound ch2B_node_chk_895 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_896 (by omega) (by omega))) else (if h : i < 1078270 then (if h : i < 1075277 then checkRangeFast_sound ch2B_node_chk_897 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_898 (by omega) (by omega)) else (if h : i < 1081263 then checkRangeFast_sound ch2B_node_chk_899 (by omega) (by omega) else checkRangeFast_sound ch2B_node_chk_900 (by omega) (by omega))))

private theorem ch2B_vext_all : ∀ i < 526145, (checkVExtAt ch2B_Ns 192 ch2B_vecs ch2B_extTbl ch2B_outPoolsI ch2B_vExt) i = true := fun i hi =>
  if h : i < 246477 then
    if h : i < 112918 then
      if h : i < 52678 then
        if h : i < 27424 then
          if h : i < 11917 then
            if h : i < 5102 then
              if h : i < 2282 then
                (if h : i < 718 then (if h : i < 293 then checkRangeFast_sound ch2B_vext_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_1 (by omega) (by omega)) else (if h : i < 1233 then checkRangeFast_sound ch2B_vext_chk_2 (by omega) (by omega) else (if h : i < 1847 then checkRangeFast_sound ch2B_vext_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_4 (by omega) (by omega))))
              else
                (if h : i < 3733 then (if h : i < 2887 then checkRangeFast_sound ch2B_vext_chk_5 (by omega) (by omega) else (if h : i < 3292 then checkRangeFast_sound ch2B_vext_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_7 (by omega) (by omega))) else (if h : i < 4172 then checkRangeFast_sound ch2B_vext_chk_8 (by omega) (by omega) else (if h : i < 4608 then checkRangeFast_sound ch2B_vext_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_10 (by omega) (by omega))))
            else
              if h : i < 8180 then
                (if h : i < 6538 then (if h : i < 5633 then checkRangeFast_sound ch2B_vext_chk_11 (by omega) (by omega) else (if h : i < 6123 then checkRangeFast_sound ch2B_vext_chk_12 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_13 (by omega) (by omega))) else (if h : i < 7056 then checkRangeFast_sound ch2B_vext_chk_14 (by omega) (by omega) else (if h : i < 7670 then checkRangeFast_sound ch2B_vext_chk_15 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_16 (by omega) (by omega))))
              else
                (if h : i < 9878 then (if h : i < 8719 then checkRangeFast_sound ch2B_vext_chk_17 (by omega) (by omega) else (if h : i < 9345 then checkRangeFast_sound ch2B_vext_chk_18 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_19 (by omega) (by omega))) else (if h : i < 10463 then checkRangeFast_sound ch2B_vext_chk_20 (by omega) (by omega) else (if h : i < 11254 then checkRangeFast_sound ch2B_vext_chk_21 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_22 (by omega) (by omega))))
          else
            if h : i < 18722 then
              if h : i < 15404 then
                (if h : i < 13592 then (if h : i < 12605 then checkRangeFast_sound ch2B_vext_chk_23 (by omega) (by omega) else (if h : i < 13119 then checkRangeFast_sound ch2B_vext_chk_24 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_25 (by omega) (by omega))) else (if h : i < 14066 then checkRangeFast_sound ch2B_vext_chk_26 (by omega) (by omega) else (if h : i < 14764 then checkRangeFast_sound ch2B_vext_chk_27 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_28 (by omega) (by omega))))
              else
                (if h : i < 17104 then (if h : i < 16059 then checkRangeFast_sound ch2B_vext_chk_29 (by omega) (by omega) else (if h : i < 16705 then checkRangeFast_sound ch2B_vext_chk_30 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_31 (by omega) (by omega))) else (if h : i < 17560 then checkRangeFast_sound ch2B_vext_chk_32 (by omega) (by omega) else (if h : i < 18095 then checkRangeFast_sound ch2B_vext_chk_33 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_34 (by omega) (by omega))))
            else
              if h : i < 22629 then
                (if h : i < 20481 then (if h : i < 19267 then checkRangeFast_sound ch2B_vext_chk_35 (by omega) (by omega) else (if h : i < 19851 then checkRangeFast_sound ch2B_vext_chk_36 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_37 (by omega) (by omega))) else (if h : i < 21137 then checkRangeFast_sound ch2B_vext_chk_38 (by omega) (by omega) else (if h : i < 21870 then checkRangeFast_sound ch2B_vext_chk_39 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_40 (by omega) (by omega))))
              else
                (if h : i < 24973 then (if h : i < 23468 then checkRangeFast_sound ch2B_vext_chk_41 (by omega) (by omega) else (if h : i < 24174 then checkRangeFast_sound ch2B_vext_chk_42 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_43 (by omega) (by omega))) else (if h : i < 25893 then checkRangeFast_sound ch2B_vext_chk_44 (by omega) (by omega) else (if h : i < 26686 then checkRangeFast_sound ch2B_vext_chk_45 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_46 (by omega) (by omega))))
        else
          if h : i < 40809 then
            if h : i < 34881 then
              if h : i < 31859 then
                (if h : i < 29859 then (if h : i < 28327 then checkRangeFast_sound ch2B_vext_chk_47 (by omega) (by omega) else (if h : i < 29047 then checkRangeFast_sound ch2B_vext_chk_48 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_49 (by omega) (by omega))) else (if h : i < 30632 then checkRangeFast_sound ch2B_vext_chk_50 (by omega) (by omega) else (if h : i < 31348 then checkRangeFast_sound ch2B_vext_chk_51 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_52 (by omega) (by omega))))
              else
                (if h : i < 33306 then (if h : i < 32487 then checkRangeFast_sound ch2B_vext_chk_53 (by omega) (by omega) else (if h : i < 32957 then checkRangeFast_sound ch2B_vext_chk_54 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_55 (by omega) (by omega))) else (if h : i < 33922 then checkRangeFast_sound ch2B_vext_chk_56 (by omega) (by omega) else (if h : i < 34479 then checkRangeFast_sound ch2B_vext_chk_57 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_58 (by omega) (by omega))))
            else
              if h : i < 37569 then
                (if h : i < 36166 then (if h : i < 35229 then checkRangeFast_sound ch2B_vext_chk_59 (by omega) (by omega) else (if h : i < 35729 then checkRangeFast_sound ch2B_vext_chk_60 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_61 (by omega) (by omega))) else (if h : i < 36526 then checkRangeFast_sound ch2B_vext_chk_62 (by omega) (by omega) else (if h : i < 37121 then checkRangeFast_sound ch2B_vext_chk_63 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_64 (by omega) (by omega))))
              else
                (if h : i < 39193 then (if h : i < 38040 then checkRangeFast_sound ch2B_vext_chk_65 (by omega) (by omega) else (if h : i < 38738 then checkRangeFast_sound ch2B_vext_chk_66 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_67 (by omega) (by omega))) else (if h : i < 39701 then checkRangeFast_sound ch2B_vext_chk_68 (by omega) (by omega) else (if h : i < 40299 then checkRangeFast_sound ch2B_vext_chk_69 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_70 (by omega) (by omega))))
          else
            if h : i < 46920 then
              if h : i < 44084 then
                (if h : i < 42525 then (if h : i < 41346 then checkRangeFast_sound ch2B_vext_chk_71 (by omega) (by omega) else (if h : i < 41829 then checkRangeFast_sound ch2B_vext_chk_72 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_73 (by omega) (by omega))) else (if h : i < 43126 then checkRangeFast_sound ch2B_vext_chk_74 (by omega) (by omega) else (if h : i < 43647 then checkRangeFast_sound ch2B_vext_chk_75 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_76 (by omega) (by omega))))
              else
                (if h : i < 45386 then (if h : i < 44517 then checkRangeFast_sound ch2B_vext_chk_77 (by omega) (by omega) else (if h : i < 44941 then checkRangeFast_sound ch2B_vext_chk_78 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_79 (by omega) (by omega))) else (if h : i < 45804 then checkRangeFast_sound ch2B_vext_chk_80 (by omega) (by omega) else (if h : i < 46323 then checkRangeFast_sound ch2B_vext_chk_81 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_82 (by omega) (by omega))))
            else
              if h : i < 49974 then
                (if h : i < 48442 then (if h : i < 47546 then checkRangeFast_sound ch2B_vext_chk_83 (by omega) (by omega) else (if h : i < 48019 then checkRangeFast_sound ch2B_vext_chk_84 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_85 (by omega) (by omega))) else (if h : i < 48879 then checkRangeFast_sound ch2B_vext_chk_86 (by omega) (by omega) else (if h : i < 49542 then checkRangeFast_sound ch2B_vext_chk_87 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_88 (by omega) (by omega))))
              else
                (if h : i < 51258 then (if h : i < 50429 then checkRangeFast_sound ch2B_vext_chk_89 (by omega) (by omega) else (if h : i < 50850 then checkRangeFast_sound ch2B_vext_chk_90 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_91 (by omega) (by omega))) else (if h : i < 51714 then checkRangeFast_sound ch2B_vext_chk_92 (by omega) (by omega) else (if h : i < 52203 then checkRangeFast_sound ch2B_vext_chk_93 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_94 (by omega) (by omega))))
      else
        if h : i < 80277 then
          if h : i < 66275 then
            if h : i < 59895 then
              if h : i < 55706 then
                (if h : i < 53990 then (if h : i < 53267 then checkRangeFast_sound ch2B_vext_chk_95 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_96 (by omega) (by omega)) else (if h : i < 54500 then checkRangeFast_sound ch2B_vext_chk_97 (by omega) (by omega) else (if h : i < 55033 then checkRangeFast_sound ch2B_vext_chk_98 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_99 (by omega) (by omega))))
              else
                (if h : i < 58075 then (if h : i < 56373 then checkRangeFast_sound ch2B_vext_chk_100 (by omega) (by omega) else (if h : i < 57299 then checkRangeFast_sound ch2B_vext_chk_101 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_102 (by omega) (by omega))) else (if h : i < 58539 then checkRangeFast_sound ch2B_vext_chk_103 (by omega) (by omega) else (if h : i < 59093 then checkRangeFast_sound ch2B_vext_chk_104 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_105 (by omega) (by omega))))
            else
              if h : i < 63597 then
                (if h : i < 61759 then (if h : i < 60732 then checkRangeFast_sound ch2B_vext_chk_106 (by omega) (by omega) else (if h : i < 61167 then checkRangeFast_sound ch2B_vext_chk_107 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_108 (by omega) (by omega))) else (if h : i < 62296 then checkRangeFast_sound ch2B_vext_chk_109 (by omega) (by omega) else (if h : i < 62924 then checkRangeFast_sound ch2B_vext_chk_110 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_111 (by omega) (by omega))))
              else
                (if h : i < 65022 then (if h : i < 64246 then checkRangeFast_sound ch2B_vext_chk_112 (by omega) (by omega) else (if h : i < 64713 then checkRangeFast_sound ch2B_vext_chk_113 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_114 (by omega) (by omega))) else (if h : i < 65347 then checkRangeFast_sound ch2B_vext_chk_115 (by omega) (by omega) else (if h : i < 65825 then checkRangeFast_sound ch2B_vext_chk_116 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_117 (by omega) (by omega))))
          else
            if h : i < 72583 then
              if h : i < 69140 then
                (if h : i < 67686 then (if h : i < 66738 then checkRangeFast_sound ch2B_vext_chk_118 (by omega) (by omega) else (if h : i < 67106 then checkRangeFast_sound ch2B_vext_chk_119 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_120 (by omega) (by omega))) else (if h : i < 68081 then checkRangeFast_sound ch2B_vext_chk_121 (by omega) (by omega) else (if h : i < 68644 then checkRangeFast_sound ch2B_vext_chk_122 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_123 (by omega) (by omega))))
              else
                (if h : i < 70658 then (if h : i < 69711 then checkRangeFast_sound ch2B_vext_chk_124 (by omega) (by omega) else (if h : i < 70245 then checkRangeFast_sound ch2B_vext_chk_125 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_126 (by omega) (by omega))) else (if h : i < 71341 then checkRangeFast_sound ch2B_vext_chk_127 (by omega) (by omega) else (if h : i < 71925 then checkRangeFast_sound ch2B_vext_chk_128 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_129 (by omega) (by omega))))
            else
              if h : i < 76451 then
                (if h : i < 74387 then (if h : i < 73180 then checkRangeFast_sound ch2B_vext_chk_130 (by omega) (by omega) else (if h : i < 73788 then checkRangeFast_sound ch2B_vext_chk_131 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_132 (by omega) (by omega))) else (if h : i < 75109 then checkRangeFast_sound ch2B_vext_chk_133 (by omega) (by omega) else (if h : i < 75773 then checkRangeFast_sound ch2B_vext_chk_134 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_135 (by omega) (by omega))))
              else
                (if h : i < 78383 then (if h : i < 77143 then checkRangeFast_sound ch2B_vext_chk_136 (by omega) (by omega) else (if h : i < 77751 then checkRangeFast_sound ch2B_vext_chk_137 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_138 (by omega) (by omega))) else (if h : i < 78959 then checkRangeFast_sound ch2B_vext_chk_139 (by omega) (by omega) else (if h : i < 79664 then checkRangeFast_sound ch2B_vext_chk_140 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_141 (by omega) (by omega))))
        else
          if h : i < 97209 then
            if h : i < 87773 then
              if h : i < 84106 then
                (if h : i < 82221 then (if h : i < 80941 then checkRangeFast_sound ch2B_vext_chk_142 (by omega) (by omega) else (if h : i < 81639 then checkRangeFast_sound ch2B_vext_chk_143 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_144 (by omega) (by omega))) else (if h : i < 82865 then checkRangeFast_sound ch2B_vext_chk_145 (by omega) (by omega) else (if h : i < 83493 then checkRangeFast_sound ch2B_vext_chk_146 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_147 (by omega) (by omega))))
              else
                (if h : i < 85890 then (if h : i < 84667 then checkRangeFast_sound ch2B_vext_chk_148 (by omega) (by omega) else (if h : i < 85267 then checkRangeFast_sound ch2B_vext_chk_149 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_150 (by omega) (by omega))) else (if h : i < 86558 then checkRangeFast_sound ch2B_vext_chk_151 (by omega) (by omega) else (if h : i < 87142 then checkRangeFast_sound ch2B_vext_chk_152 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_153 (by omega) (by omega))))
            else
              if h : i < 92310 then
                (if h : i < 90059 then (if h : i < 88464 then checkRangeFast_sound ch2B_vext_chk_154 (by omega) (by omega) else (if h : i < 89148 then checkRangeFast_sound ch2B_vext_chk_155 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_156 (by omega) (by omega))) else (if h : i < 90752 then checkRangeFast_sound ch2B_vext_chk_157 (by omega) (by omega) else (if h : i < 91525 then checkRangeFast_sound ch2B_vext_chk_158 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_159 (by omega) (by omega))))
              else
                (if h : i < 94837 then (if h : i < 93255 then checkRangeFast_sound ch2B_vext_chk_160 (by omega) (by omega) else (if h : i < 94099 then checkRangeFast_sound ch2B_vext_chk_161 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_162 (by omega) (by omega))) else (if h : i < 95621 then checkRangeFast_sound ch2B_vext_chk_163 (by omega) (by omega) else (if h : i < 96578 then checkRangeFast_sound ch2B_vext_chk_164 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_165 (by omega) (by omega))))
          else
            if h : i < 104663 then
              if h : i < 100992 then
                (if h : i < 99476 then (if h : i < 97959 then checkRangeFast_sound ch2B_vext_chk_166 (by omega) (by omega) else (if h : i < 98653 then checkRangeFast_sound ch2B_vext_chk_167 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_168 (by omega) (by omega))) else (if h : i < 100012 then checkRangeFast_sound ch2B_vext_chk_169 (by omega) (by omega) else (if h : i < 100546 then checkRangeFast_sound ch2B_vext_chk_170 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_171 (by omega) (by omega))))
              else
                (if h : i < 102711 then (if h : i < 101536 then checkRangeFast_sound ch2B_vext_chk_172 (by omega) (by omega) else (if h : i < 102106 then checkRangeFast_sound ch2B_vext_chk_173 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_174 (by omega) (by omega))) else (if h : i < 103342 then checkRangeFast_sound ch2B_vext_chk_175 (by omega) (by omega) else (if h : i < 103967 then checkRangeFast_sound ch2B_vext_chk_176 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_177 (by omega) (by omega))))
            else
              if h : i < 108903 then
                (if h : i < 106889 then (if h : i < 105356 then checkRangeFast_sound ch2B_vext_chk_178 (by omega) (by omega) else (if h : i < 106095 then checkRangeFast_sound ch2B_vext_chk_179 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_180 (by omega) (by omega))) else (if h : i < 107545 then checkRangeFast_sound ch2B_vext_chk_181 (by omega) (by omega) else (if h : i < 108208 then checkRangeFast_sound ch2B_vext_chk_182 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_183 (by omega) (by omega))))
              else
                (if h : i < 110941 then (if h : i < 109560 then checkRangeFast_sound ch2B_vext_chk_184 (by omega) (by omega) else (if h : i < 110282 then checkRangeFast_sound ch2B_vext_chk_185 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_186 (by omega) (by omega))) else (if h : i < 111637 then checkRangeFast_sound ch2B_vext_chk_187 (by omega) (by omega) else (if h : i < 112259 then checkRangeFast_sound ch2B_vext_chk_188 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_189 (by omega) (by omega))))
    else
      if h : i < 179786 then
        if h : i < 146472 then
          if h : i < 130232 then
            if h : i < 121610 then
              if h : i < 116457 then
                (if h : i < 114240 then (if h : i < 113619 then checkRangeFast_sound ch2B_vext_chk_190 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_191 (by omega) (by omega)) else (if h : i < 114926 then checkRangeFast_sound ch2B_vext_chk_192 (by omega) (by omega) else (if h : i < 115706 then checkRangeFast_sound ch2B_vext_chk_193 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_194 (by omega) (by omega))))
              else
                (if h : i < 119051 then (if h : i < 117387 then checkRangeFast_sound ch2B_vext_chk_195 (by omega) (by omega) else (if h : i < 118078 then checkRangeFast_sound ch2B_vext_chk_196 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_197 (by omega) (by omega))) else (if h : i < 119938 then checkRangeFast_sound ch2B_vext_chk_198 (by omega) (by omega) else (if h : i < 120921 then checkRangeFast_sound ch2B_vext_chk_199 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_200 (by omega) (by omega))))
            else
              if h : i < 126447 then
                (if h : i < 124147 then (if h : i < 122379 then checkRangeFast_sound ch2B_vext_chk_201 (by omega) (by omega) else (if h : i < 123350 then checkRangeFast_sound ch2B_vext_chk_202 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_203 (by omega) (by omega))) else (if h : i < 124909 then checkRangeFast_sound ch2B_vext_chk_204 (by omega) (by omega) else (if h : i < 125664 then checkRangeFast_sound ch2B_vext_chk_205 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_206 (by omega) (by omega))))
              else
                (if h : i < 128281 then (if h : i < 127209 then checkRangeFast_sound ch2B_vext_chk_207 (by omega) (by omega) else (if h : i < 127722 then checkRangeFast_sound ch2B_vext_chk_208 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_209 (by omega) (by omega))) else (if h : i < 129020 then checkRangeFast_sound ch2B_vext_chk_210 (by omega) (by omega) else (if h : i < 129554 then checkRangeFast_sound ch2B_vext_chk_211 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_212 (by omega) (by omega))))
          else
            if h : i < 137933 then
              if h : i < 133891 then
                (if h : i < 132095 then (if h : i < 130910 then checkRangeFast_sound ch2B_vext_chk_213 (by omega) (by omega) else (if h : i < 131515 then checkRangeFast_sound ch2B_vext_chk_214 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_215 (by omega) (by omega))) else (if h : i < 132674 then checkRangeFast_sound ch2B_vext_chk_216 (by omega) (by omega) else (if h : i < 133203 then checkRangeFast_sound ch2B_vext_chk_217 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_218 (by omega) (by omega))))
              else
                (if h : i < 135820 then (if h : i < 134498 then checkRangeFast_sound ch2B_vext_chk_219 (by omega) (by omega) else (if h : i < 135076 then checkRangeFast_sound ch2B_vext_chk_220 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_221 (by omega) (by omega))) else (if h : i < 136477 then checkRangeFast_sound ch2B_vext_chk_222 (by omega) (by omega) else (if h : i < 137168 then checkRangeFast_sound ch2B_vext_chk_223 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_224 (by omega) (by omega))))
            else
              if h : i < 142333 then
                (if h : i < 140140 then (if h : i < 138605 then checkRangeFast_sound ch2B_vext_chk_225 (by omega) (by omega) else (if h : i < 139294 then checkRangeFast_sound ch2B_vext_chk_226 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_227 (by omega) (by omega))) else (if h : i < 140820 then checkRangeFast_sound ch2B_vext_chk_228 (by omega) (by omega) else (if h : i < 141547 then checkRangeFast_sound ch2B_vext_chk_229 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_230 (by omega) (by omega))))
              else
                (if h : i < 144429 then (if h : i < 143082 then checkRangeFast_sound ch2B_vext_chk_231 (by omega) (by omega) else (if h : i < 143765 then checkRangeFast_sound ch2B_vext_chk_232 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_233 (by omega) (by omega))) else (if h : i < 145088 then checkRangeFast_sound ch2B_vext_chk_234 (by omega) (by omega) else (if h : i < 145811 then checkRangeFast_sound ch2B_vext_chk_235 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_236 (by omega) (by omega))))
        else
          if h : i < 163938 then
            if h : i < 154544 then
              if h : i < 150555 then
                (if h : i < 148556 then (if h : i < 147124 then checkRangeFast_sound ch2B_vext_chk_237 (by omega) (by omega) else (if h : i < 147834 then checkRangeFast_sound ch2B_vext_chk_238 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_239 (by omega) (by omega))) else (if h : i < 149218 then checkRangeFast_sound ch2B_vext_chk_240 (by omega) (by omega) else (if h : i < 149862 then checkRangeFast_sound ch2B_vext_chk_241 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_242 (by omega) (by omega))))
              else
                (if h : i < 152543 then (if h : i < 151253 then checkRangeFast_sound ch2B_vext_chk_243 (by omega) (by omega) else (if h : i < 151884 then checkRangeFast_sound ch2B_vext_chk_244 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_245 (by omega) (by omega))) else (if h : i < 153248 then checkRangeFast_sound ch2B_vext_chk_246 (by omega) (by omega) else (if h : i < 153921 then checkRangeFast_sound ch2B_vext_chk_247 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_248 (by omega) (by omega))))
            else
              if h : i < 158966 then
                (if h : i < 156630 then (if h : i < 155195 then checkRangeFast_sound ch2B_vext_chk_249 (by omega) (by omega) else (if h : i < 155888 then checkRangeFast_sound ch2B_vext_chk_250 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_251 (by omega) (by omega))) else (if h : i < 157343 then checkRangeFast_sound ch2B_vext_chk_252 (by omega) (by omega) else (if h : i < 158124 then checkRangeFast_sound ch2B_vext_chk_253 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_254 (by omega) (by omega))))
              else
                (if h : i < 161356 then (if h : i < 159720 then checkRangeFast_sound ch2B_vext_chk_255 (by omega) (by omega) else (if h : i < 160518 then checkRangeFast_sound ch2B_vext_chk_256 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_257 (by omega) (by omega))) else (if h : i < 162295 then checkRangeFast_sound ch2B_vext_chk_258 (by omega) (by omega) else (if h : i < 163239 then checkRangeFast_sound ch2B_vext_chk_259 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_260 (by omega) (by omega))))
          else
            if h : i < 172485 then
              if h : i < 168713 then
                (if h : i < 166518 then (if h : i < 164677 then checkRangeFast_sound ch2B_vext_chk_261 (by omega) (by omega) else (if h : i < 165587 then checkRangeFast_sound ch2B_vext_chk_262 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_263 (by omega) (by omega))) else (if h : i < 167187 then checkRangeFast_sound ch2B_vext_chk_264 (by omega) (by omega) else (if h : i < 167951 then checkRangeFast_sound ch2B_vext_chk_265 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_266 (by omega) (by omega))))
              else
                (if h : i < 170847 then (if h : i < 169544 then checkRangeFast_sound ch2B_vext_chk_267 (by omega) (by omega) else (if h : i < 170353 then checkRangeFast_sound ch2B_vext_chk_268 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_269 (by omega) (by omega))) else (if h : i < 171442 then checkRangeFast_sound ch2B_vext_chk_270 (by omega) (by omega) else (if h : i < 171996 then checkRangeFast_sound ch2B_vext_chk_271 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_272 (by omega) (by omega))))
            else
              if h : i < 175605 then
                (if h : i < 174029 then (if h : i < 173023 then checkRangeFast_sound ch2B_vext_chk_273 (by omega) (by omega) else (if h : i < 173449 then checkRangeFast_sound ch2B_vext_chk_274 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_275 (by omega) (by omega))) else (if h : i < 174535 then checkRangeFast_sound ch2B_vext_chk_276 (by omega) (by omega) else (if h : i < 175106 then checkRangeFast_sound ch2B_vext_chk_277 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_278 (by omega) (by omega))))
              else
                (if h : i < 177553 then (if h : i < 176047 then checkRangeFast_sound ch2B_vext_chk_279 (by omega) (by omega) else (if h : i < 176812 then checkRangeFast_sound ch2B_vext_chk_280 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_281 (by omega) (by omega))) else (if h : i < 178286 then checkRangeFast_sound ch2B_vext_chk_282 (by omega) (by omega) else (if h : i < 179017 then checkRangeFast_sound ch2B_vext_chk_283 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_284 (by omega) (by omega))))
      else
        if h : i < 213743 then
          if h : i < 197221 then
            if h : i < 188099 then
              if h : i < 184041 then
                (if h : i < 181969 then (if h : i < 180512 then checkRangeFast_sound ch2B_vext_chk_285 (by omega) (by omega) else (if h : i < 181312 then checkRangeFast_sound ch2B_vext_chk_286 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_287 (by omega) (by omega))) else (if h : i < 182698 then checkRangeFast_sound ch2B_vext_chk_288 (by omega) (by omega) else (if h : i < 183371 then checkRangeFast_sound ch2B_vext_chk_289 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_290 (by omega) (by omega))))
              else
                (if h : i < 186135 then (if h : i < 184744 then checkRangeFast_sound ch2B_vext_chk_291 (by omega) (by omega) else (if h : i < 185501 then checkRangeFast_sound ch2B_vext_chk_292 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_293 (by omega) (by omega))) else (if h : i < 186817 then checkRangeFast_sound ch2B_vext_chk_294 (by omega) (by omega) else (if h : i < 187432 then checkRangeFast_sound ch2B_vext_chk_295 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_296 (by omega) (by omega))))
            else
              if h : i < 192346 then
                (if h : i < 190247 then (if h : i < 188874 then checkRangeFast_sound ch2B_vext_chk_297 (by omega) (by omega) else (if h : i < 189592 then checkRangeFast_sound ch2B_vext_chk_298 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_299 (by omega) (by omega))) else (if h : i < 190913 then checkRangeFast_sound ch2B_vext_chk_300 (by omega) (by omega) else (if h : i < 191646 then checkRangeFast_sound ch2B_vext_chk_301 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_302 (by omega) (by omega))))
              else
                (if h : i < 194696 then (if h : i < 193079 then checkRangeFast_sound ch2B_vext_chk_303 (by omega) (by omega) else (if h : i < 193967 then checkRangeFast_sound ch2B_vext_chk_304 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_305 (by omega) (by omega))) else (if h : i < 195464 then checkRangeFast_sound ch2B_vext_chk_306 (by omega) (by omega) else (if h : i < 196318 then checkRangeFast_sound ch2B_vext_chk_307 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_308 (by omega) (by omega))))
          else
            if h : i < 206868 then
              if h : i < 202315 then
                (if h : i < 199725 then (if h : i < 198184 then checkRangeFast_sound ch2B_vext_chk_309 (by omega) (by omega) else (if h : i < 198996 then checkRangeFast_sound ch2B_vext_chk_310 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_311 (by omega) (by omega))) else (if h : i < 200526 then checkRangeFast_sound ch2B_vext_chk_312 (by omega) (by omega) else (if h : i < 201506 then checkRangeFast_sound ch2B_vext_chk_313 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_314 (by omega) (by omega))))
              else
                (if h : i < 204558 then (if h : i < 202969 then checkRangeFast_sound ch2B_vext_chk_315 (by omega) (by omega) else (if h : i < 203760 then checkRangeFast_sound ch2B_vext_chk_316 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_317 (by omega) (by omega))) else (if h : i < 205255 then checkRangeFast_sound ch2B_vext_chk_318 (by omega) (by omega) else (if h : i < 206046 then checkRangeFast_sound ch2B_vext_chk_319 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_320 (by omega) (by omega))))
            else
              if h : i < 210377 then
                (if h : i < 208550 then (if h : i < 207277 then checkRangeFast_sound ch2B_vext_chk_321 (by omega) (by omega) else (if h : i < 207861 then checkRangeFast_sound ch2B_vext_chk_322 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_323 (by omega) (by omega))) else (if h : i < 209201 then checkRangeFast_sound ch2B_vext_chk_324 (by omega) (by omega) else (if h : i < 209806 then checkRangeFast_sound ch2B_vext_chk_325 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_326 (by omega) (by omega))))
              else
                (if h : i < 211955 then (if h : i < 210908 then checkRangeFast_sound ch2B_vext_chk_327 (by omega) (by omega) else (if h : i < 211458 then checkRangeFast_sound ch2B_vext_chk_328 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_329 (by omega) (by omega))) else (if h : i < 212558 then checkRangeFast_sound ch2B_vext_chk_330 (by omega) (by omega) else (if h : i < 213086 then checkRangeFast_sound ch2B_vext_chk_331 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_332 (by omega) (by omega))))
        else
          if h : i < 229779 then
            if h : i < 221920 then
              if h : i < 217834 then
                (if h : i < 215666 then (if h : i < 214299 then checkRangeFast_sound ch2B_vext_chk_333 (by omega) (by omega) else (if h : i < 215010 then checkRangeFast_sound ch2B_vext_chk_334 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_335 (by omega) (by omega))) else (if h : i < 216420 then checkRangeFast_sound ch2B_vext_chk_336 (by omega) (by omega) else (if h : i < 217153 then checkRangeFast_sound ch2B_vext_chk_337 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_338 (by omega) (by omega))))
              else
                (if h : i < 220046 then (if h : i < 218570 then checkRangeFast_sound ch2B_vext_chk_339 (by omega) (by omega) else (if h : i < 219403 then checkRangeFast_sound ch2B_vext_chk_340 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_341 (by omega) (by omega))) else (if h : i < 220571 then checkRangeFast_sound ch2B_vext_chk_342 (by omega) (by omega) else (if h : i < 221268 then checkRangeFast_sound ch2B_vext_chk_343 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_344 (by omega) (by omega))))
            else
              if h : i < 225846 then
                (if h : i < 224007 then (if h : i < 222595 then checkRangeFast_sound ch2B_vext_chk_345 (by omega) (by omega) else (if h : i < 223368 then checkRangeFast_sound ch2B_vext_chk_346 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_347 (by omega) (by omega))) else (if h : i < 224583 then checkRangeFast_sound ch2B_vext_chk_348 (by omega) (by omega) else (if h : i < 225097 then checkRangeFast_sound ch2B_vext_chk_349 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_350 (by omega) (by omega))))
              else
                (if h : i < 227700 then (if h : i < 226394 then checkRangeFast_sound ch2B_vext_chk_351 (by omega) (by omega) else (if h : i < 227099 then checkRangeFast_sound ch2B_vext_chk_352 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_353 (by omega) (by omega))) else (if h : i < 228330 then checkRangeFast_sound ch2B_vext_chk_354 (by omega) (by omega) else (if h : i < 229108 then checkRangeFast_sound ch2B_vext_chk_355 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_356 (by omega) (by omega))))
          else
            if h : i < 239711 then
              if h : i < 234940 then
                (if h : i < 232206 then (if h : i < 230686 then checkRangeFast_sound ch2B_vext_chk_357 (by omega) (by omega) else (if h : i < 231456 then checkRangeFast_sound ch2B_vext_chk_358 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_359 (by omega) (by omega))) else (if h : i < 233106 then checkRangeFast_sound ch2B_vext_chk_360 (by omega) (by omega) else (if h : i < 233985 then checkRangeFast_sound ch2B_vext_chk_361 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_362 (by omega) (by omega))))
              else
                (if h : i < 237406 then (if h : i < 235692 then checkRangeFast_sound ch2B_vext_chk_363 (by omega) (by omega) else (if h : i < 236428 then checkRangeFast_sound ch2B_vext_chk_364 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_365 (by omega) (by omega))) else (if h : i < 238186 then checkRangeFast_sound ch2B_vext_chk_366 (by omega) (by omega) else (if h : i < 238923 then checkRangeFast_sound ch2B_vext_chk_367 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_368 (by omega) (by omega))))
            else
              if h : i < 243188 then
                (if h : i < 242062 then (if h : i < 240486 then checkRangeFast_sound ch2B_vext_chk_369 (by omega) (by omega) else (if h : i < 241321 then checkRangeFast_sound ch2B_vext_chk_370 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_371 (by omega) (by omega))) else (if h : i < 242339 then checkRangeFast_sound ch2B_vext_chk_372 (by omega) (by omega) else (if h : i < 242719 then checkRangeFast_sound ch2B_vext_chk_373 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_374 (by omega) (by omega))))
              else
                (if h : i < 245017 then (if h : i < 243703 then checkRangeFast_sound ch2B_vext_chk_375 (by omega) (by omega) else (if h : i < 244463 then checkRangeFast_sound ch2B_vext_chk_376 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_377 (by omega) (by omega))) else (if h : i < 245402 then checkRangeFast_sound ch2B_vext_chk_378 (by omega) (by omega) else (if h : i < 245967 then checkRangeFast_sound ch2B_vext_chk_379 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_380 (by omega) (by omega))))
  else
    if h : i < 380034 then
      if h : i < 309807 then
        if h : i < 277832 then
          if h : i < 260662 then
            if h : i < 252133 then
              if h : i < 248833 then
                (if h : i < 247449 then (if h : i < 247010 then checkRangeFast_sound ch2B_vext_chk_381 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_382 (by omega) (by omega)) else (if h : i < 247691 then checkRangeFast_sound ch2B_vext_chk_383 (by omega) (by omega) else (if h : i < 248232 then checkRangeFast_sound ch2B_vext_chk_384 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_385 (by omega) (by omega))))
              else
                (if h : i < 250329 then (if h : i < 249215 then checkRangeFast_sound ch2B_vext_chk_386 (by omega) (by omega) else (if h : i < 249802 then checkRangeFast_sound ch2B_vext_chk_387 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_388 (by omega) (by omega))) else (if h : i < 250988 then checkRangeFast_sound ch2B_vext_chk_389 (by omega) (by omega) else (if h : i < 251548 then checkRangeFast_sound ch2B_vext_chk_390 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_391 (by omega) (by omega))))
            else
              if h : i < 256457 then
                (if h : i < 254292 then (if h : i < 252926 then checkRangeFast_sound ch2B_vext_chk_392 (by omega) (by omega) else (if h : i < 253728 then checkRangeFast_sound ch2B_vext_chk_393 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_394 (by omega) (by omega))) else (if h : i < 254971 then checkRangeFast_sound ch2B_vext_chk_395 (by omega) (by omega) else (if h : i < 255704 then checkRangeFast_sound ch2B_vext_chk_396 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_397 (by omega) (by omega))))
              else
                (if h : i < 258832 then (if h : i < 257171 then checkRangeFast_sound ch2B_vext_chk_398 (by omega) (by omega) else (if h : i < 257958 then checkRangeFast_sound ch2B_vext_chk_399 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_400 (by omega) (by omega))) else (if h : i < 259419 then checkRangeFast_sound ch2B_vext_chk_401 (by omega) (by omega) else (if h : i < 260020 then checkRangeFast_sound ch2B_vext_chk_402 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_403 (by omega) (by omega))))
          else
            if h : i < 268538 then
              if h : i < 264881 then
                (if h : i < 262714 then (if h : i < 261362 then checkRangeFast_sound ch2B_vext_chk_404 (by omega) (by omega) else (if h : i < 262038 then checkRangeFast_sound ch2B_vext_chk_405 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_406 (by omega) (by omega))) else (if h : i < 263573 then checkRangeFast_sound ch2B_vext_chk_407 (by omega) (by omega) else (if h : i < 264374 then checkRangeFast_sound ch2B_vext_chk_408 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_409 (by omega) (by omega))))
              else
                (if h : i < 266575 then (if h : i < 265458 then checkRangeFast_sound ch2B_vext_chk_410 (by omega) (by omega) else (if h : i < 266010 then checkRangeFast_sound ch2B_vext_chk_411 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_412 (by omega) (by omega))) else (if h : i < 267218 then checkRangeFast_sound ch2B_vext_chk_413 (by omega) (by omega) else (if h : i < 267876 then checkRangeFast_sound ch2B_vext_chk_414 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_415 (by omega) (by omega))))
            else
              if h : i < 272861 then
                (if h : i < 270562 then (if h : i < 269187 then checkRangeFast_sound ch2B_vext_chk_416 (by omega) (by omega) else (if h : i < 269796 then checkRangeFast_sound ch2B_vext_chk_417 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_418 (by omega) (by omega))) else (if h : i < 271192 then checkRangeFast_sound ch2B_vext_chk_419 (by omega) (by omega) else (if h : i < 272034 then checkRangeFast_sound ch2B_vext_chk_420 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_421 (by omega) (by omega))))
              else
                (if h : i < 275274 then (if h : i < 273549 then checkRangeFast_sound ch2B_vext_chk_422 (by omega) (by omega) else (if h : i < 274473 then checkRangeFast_sound ch2B_vext_chk_423 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_424 (by omega) (by omega))) else (if h : i < 276246 then checkRangeFast_sound ch2B_vext_chk_425 (by omega) (by omega) else (if h : i < 277093 then checkRangeFast_sound ch2B_vext_chk_426 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_427 (by omega) (by omega))))
        else
          if h : i < 293080 then
            if h : i < 286157 then
              if h : i < 282575 then
                (if h : i < 280296 then (if h : i < 278601 then checkRangeFast_sound ch2B_vext_chk_428 (by omega) (by omega) else (if h : i < 279584 then checkRangeFast_sound ch2B_vext_chk_429 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_430 (by omega) (by omega))) else (if h : i < 281071 then checkRangeFast_sound ch2B_vext_chk_431 (by omega) (by omega) else (if h : i < 281851 then checkRangeFast_sound ch2B_vext_chk_432 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_433 (by omega) (by omega))))
              else
                (if h : i < 284469 then (if h : i < 283411 then checkRangeFast_sound ch2B_vext_chk_434 (by omega) (by omega) else (if h : i < 284048 then checkRangeFast_sound ch2B_vext_chk_435 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_436 (by omega) (by omega))) else (if h : i < 284978 then checkRangeFast_sound ch2B_vext_chk_437 (by omega) (by omega) else (if h : i < 285555 then checkRangeFast_sound ch2B_vext_chk_438 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_439 (by omega) (by omega))))
            else
              if h : i < 289826 then
                (if h : i < 288001 then (if h : i < 286914 then checkRangeFast_sound ch2B_vext_chk_440 (by omega) (by omega) else (if h : i < 287483 then checkRangeFast_sound ch2B_vext_chk_441 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_442 (by omega) (by omega))) else (if h : i < 288660 then checkRangeFast_sound ch2B_vext_chk_443 (by omega) (by omega) else (if h : i < 289170 then checkRangeFast_sound ch2B_vext_chk_444 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_445 (by omega) (by omega))))
              else
                (if h : i < 291407 then (if h : i < 290410 then checkRangeFast_sound ch2B_vext_chk_446 (by omega) (by omega) else (if h : i < 290841 then checkRangeFast_sound ch2B_vext_chk_447 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_448 (by omega) (by omega))) else (if h : i < 292017 then checkRangeFast_sound ch2B_vext_chk_449 (by omega) (by omega) else (if h : i < 292604 then checkRangeFast_sound ch2B_vext_chk_450 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_451 (by omega) (by omega))))
          else
            if h : i < 301561 then
              if h : i < 297091 then
                (if h : i < 295075 then (if h : i < 293858 then checkRangeFast_sound ch2B_vext_chk_452 (by omega) (by omega) else (if h : i < 294457 then checkRangeFast_sound ch2B_vext_chk_453 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_454 (by omega) (by omega))) else (if h : i < 295590 then checkRangeFast_sound ch2B_vext_chk_455 (by omega) (by omega) else (if h : i < 296483 then checkRangeFast_sound ch2B_vext_chk_456 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_457 (by omega) (by omega))))
              else
                (if h : i < 299395 then (if h : i < 297816 then checkRangeFast_sound ch2B_vext_chk_458 (by omega) (by omega) else (if h : i < 298722 then checkRangeFast_sound ch2B_vext_chk_459 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_460 (by omega) (by omega))) else (if h : i < 300015 then checkRangeFast_sound ch2B_vext_chk_461 (by omega) (by omega) else (if h : i < 300747 then checkRangeFast_sound ch2B_vext_chk_462 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_463 (by omega) (by omega))))
            else
              if h : i < 305901 then
                (if h : i < 303596 then (if h : i < 302225 then checkRangeFast_sound ch2B_vext_chk_464 (by omega) (by omega) else (if h : i < 302910 then checkRangeFast_sound ch2B_vext_chk_465 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_466 (by omega) (by omega))) else (if h : i < 304481 then checkRangeFast_sound ch2B_vext_chk_467 (by omega) (by omega) else (if h : i < 305220 then checkRangeFast_sound ch2B_vext_chk_468 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_469 (by omega) (by omega))))
              else
                (if h : i < 307884 then (if h : i < 306559 then checkRangeFast_sound ch2B_vext_chk_470 (by omega) (by omega) else (if h : i < 307265 then checkRangeFast_sound ch2B_vext_chk_471 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_472 (by omega) (by omega))) else (if h : i < 308521 then checkRangeFast_sound ch2B_vext_chk_473 (by omega) (by omega) else (if h : i < 309137 then checkRangeFast_sound ch2B_vext_chk_474 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_475 (by omega) (by omega))))
      else
        if h : i < 343658 then
          if h : i < 326527 then
            if h : i < 317209 then
              if h : i < 313219 then
                (if h : i < 311406 then (if h : i < 310676 then checkRangeFast_sound ch2B_vext_chk_476 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_477 (by omega) (by omega)) else (if h : i < 312023 then checkRangeFast_sound ch2B_vext_chk_478 (by omega) (by omega) else (if h : i < 312685 then checkRangeFast_sound ch2B_vext_chk_479 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_480 (by omega) (by omega))))
              else
                (if h : i < 315349 then (if h : i < 313890 then checkRangeFast_sound ch2B_vext_chk_481 (by omega) (by omega) else (if h : i < 314676 then checkRangeFast_sound ch2B_vext_chk_482 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_483 (by omega) (by omega))) else (if h : i < 315959 then checkRangeFast_sound ch2B_vext_chk_484 (by omega) (by omega) else (if h : i < 316604 then checkRangeFast_sound ch2B_vext_chk_485 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_486 (by omega) (by omega))))
            else
              if h : i < 321625 then
                (if h : i < 319299 then (if h : i < 317866 then checkRangeFast_sound ch2B_vext_chk_487 (by omega) (by omega) else (if h : i < 318593 then checkRangeFast_sound ch2B_vext_chk_488 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_489 (by omega) (by omega))) else (if h : i < 320149 then checkRangeFast_sound ch2B_vext_chk_490 (by omega) (by omega) else (if h : i < 320922 then checkRangeFast_sound ch2B_vext_chk_491 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_492 (by omega) (by omega))))
              else
                (if h : i < 324169 then (if h : i < 322410 then checkRangeFast_sound ch2B_vext_chk_493 (by omega) (by omega) else (if h : i < 323231 then checkRangeFast_sound ch2B_vext_chk_494 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_495 (by omega) (by omega))) else (if h : i < 325152 then checkRangeFast_sound ch2B_vext_chk_496 (by omega) (by omega) else (if h : i < 325851 then checkRangeFast_sound ch2B_vext_chk_497 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_498 (by omega) (by omega))))
          else
            if h : i < 335441 then
              if h : i < 331194 then
                (if h : i < 328995 then (if h : i < 327334 then checkRangeFast_sound ch2B_vext_chk_499 (by omega) (by omega) else (if h : i < 328322 then checkRangeFast_sound ch2B_vext_chk_500 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_501 (by omega) (by omega))) else (if h : i < 329627 then checkRangeFast_sound ch2B_vext_chk_502 (by omega) (by omega) else (if h : i < 330417 then checkRangeFast_sound ch2B_vext_chk_503 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_504 (by omega) (by omega))))
              else
                (if h : i < 333534 then (if h : i < 331870 then checkRangeFast_sound ch2B_vext_chk_505 (by omega) (by omega) else (if h : i < 332705 then checkRangeFast_sound ch2B_vext_chk_506 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_507 (by omega) (by omega))) else (if h : i < 334109 then checkRangeFast_sound ch2B_vext_chk_508 (by omega) (by omega) else (if h : i < 334773 then checkRangeFast_sound ch2B_vext_chk_509 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_510 (by omega) (by omega))))
            else
              if h : i < 339816 then
                (if h : i < 337744 then (if h : i < 336262 then checkRangeFast_sound ch2B_vext_chk_511 (by omega) (by omega) else (if h : i < 337027 then checkRangeFast_sound ch2B_vext_chk_512 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_513 (by omega) (by omega))) else (if h : i < 338417 then checkRangeFast_sound ch2B_vext_chk_514 (by omega) (by omega) else (if h : i < 339134 then checkRangeFast_sound ch2B_vext_chk_515 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_516 (by omega) (by omega))))
              else
                (if h : i < 341556 then (if h : i < 340152 then checkRangeFast_sound ch2B_vext_chk_517 (by omega) (by omega) else (if h : i < 340837 then checkRangeFast_sound ch2B_vext_chk_518 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_519 (by omega) (by omega))) else (if h : i < 342207 then checkRangeFast_sound ch2B_vext_chk_520 (by omega) (by omega) else (if h : i < 342934 then checkRangeFast_sound ch2B_vext_chk_521 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_522 (by omega) (by omega))))
        else
          if h : i < 361659 then
            if h : i < 352940 then
              if h : i < 348272 then
                (if h : i < 345891 then (if h : i < 344353 then checkRangeFast_sound ch2B_vext_chk_523 (by omega) (by omega) else (if h : i < 345126 then checkRangeFast_sound ch2B_vext_chk_524 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_525 (by omega) (by omega))) else (if h : i < 346782 then checkRangeFast_sound ch2B_vext_chk_526 (by omega) (by omega) else (if h : i < 347470 then checkRangeFast_sound ch2B_vext_chk_527 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_528 (by omega) (by omega))))
              else
                (if h : i < 350568 then (if h : i < 349082 then checkRangeFast_sound ch2B_vext_chk_529 (by omega) (by omega) else (if h : i < 349809 then checkRangeFast_sound ch2B_vext_chk_530 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_531 (by omega) (by omega))) else (if h : i < 351431 then checkRangeFast_sound ch2B_vext_chk_532 (by omega) (by omega) else (if h : i < 352209 then checkRangeFast_sound ch2B_vext_chk_533 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_534 (by omega) (by omega))))
            else
              if h : i < 357385 then
                (if h : i < 355046 then (if h : i < 353681 then checkRangeFast_sound ch2B_vext_chk_535 (by omega) (by omega) else (if h : i < 354365 then checkRangeFast_sound ch2B_vext_chk_536 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_537 (by omega) (by omega))) else (if h : i < 355723 then checkRangeFast_sound ch2B_vext_chk_538 (by omega) (by omega) else (if h : i < 356547 then checkRangeFast_sound ch2B_vext_chk_539 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_540 (by omega) (by omega))))
              else
                (if h : i < 359440 then (if h : i < 358055 then checkRangeFast_sound ch2B_vext_chk_541 (by omega) (by omega) else (if h : i < 358770 then checkRangeFast_sound ch2B_vext_chk_542 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_543 (by omega) (by omega))) else (if h : i < 360245 then checkRangeFast_sound ch2B_vext_chk_544 (by omega) (by omega) else (if h : i < 360938 then checkRangeFast_sound ch2B_vext_chk_545 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_546 (by omega) (by omega))))
          else
            if h : i < 371185 then
              if h : i < 366158 then
                (if h : i < 363759 then (if h : i < 362332 then checkRangeFast_sound ch2B_vext_chk_547 (by omega) (by omega) else (if h : i < 362994 then checkRangeFast_sound ch2B_vext_chk_548 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_549 (by omega) (by omega))) else (if h : i < 364509 then checkRangeFast_sound ch2B_vext_chk_550 (by omega) (by omega) else (if h : i < 365316 then checkRangeFast_sound ch2B_vext_chk_551 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_552 (by omega) (by omega))))
              else
                (if h : i < 368659 then (if h : i < 366864 then checkRangeFast_sound ch2B_vext_chk_553 (by omega) (by omega) else (if h : i < 367794 then checkRangeFast_sound ch2B_vext_chk_554 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_555 (by omega) (by omega))) else (if h : i < 369653 then checkRangeFast_sound ch2B_vext_chk_556 (by omega) (by omega) else (if h : i < 370458 then checkRangeFast_sound ch2B_vext_chk_557 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_558 (by omega) (by omega))))
            else
              if h : i < 376071 then
                (if h : i < 373703 then (if h : i < 372072 then checkRangeFast_sound ch2B_vext_chk_559 (by omega) (by omega) else (if h : i < 373023 then checkRangeFast_sound ch2B_vext_chk_560 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_561 (by omega) (by omega))) else (if h : i < 374503 then checkRangeFast_sound ch2B_vext_chk_562 (by omega) (by omega) else (if h : i < 375267 then checkRangeFast_sound ch2B_vext_chk_563 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_564 (by omega) (by omega))))
              else
                (if h : i < 378123 then (if h : i < 376817 then checkRangeFast_sound ch2B_vext_chk_565 (by omega) (by omega) else (if h : i < 377426 then checkRangeFast_sound ch2B_vext_chk_566 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_567 (by omega) (by omega))) else (if h : i < 378775 then checkRangeFast_sound ch2B_vext_chk_568 (by omega) (by omega) else (if h : i < 379364 then checkRangeFast_sound ch2B_vext_chk_569 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_570 (by omega) (by omega))))
    else
      if h : i < 452777 then
        if h : i < 416180 then
          if h : i < 397993 then
            if h : i < 388403 then
              if h : i < 383929 then
                (if h : i < 381577 then (if h : i < 380773 then checkRangeFast_sound ch2B_vext_chk_571 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_572 (by omega) (by omega)) else (if h : i < 382369 then checkRangeFast_sound ch2B_vext_chk_573 (by omega) (by omega) else (if h : i < 383114 then checkRangeFast_sound ch2B_vext_chk_574 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_575 (by omega) (by omega))))
              else
                (if h : i < 386150 then (if h : i < 384709 then checkRangeFast_sound ch2B_vext_chk_576 (by omega) (by omega) else (if h : i < 385381 then checkRangeFast_sound ch2B_vext_chk_577 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_578 (by omega) (by omega))) else (if h : i < 386948 then checkRangeFast_sound ch2B_vext_chk_579 (by omega) (by omega) else (if h : i < 387622 then checkRangeFast_sound ch2B_vext_chk_580 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_581 (by omega) (by omega))))
            else
              if h : i < 393004 then
                (if h : i < 390514 then (if h : i < 389114 then checkRangeFast_sound ch2B_vext_chk_582 (by omega) (by omega) else (if h : i < 389783 then checkRangeFast_sound ch2B_vext_chk_583 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_584 (by omega) (by omega))) else (if h : i < 391305 then checkRangeFast_sound ch2B_vext_chk_585 (by omega) (by omega) else (if h : i < 392136 then checkRangeFast_sound ch2B_vext_chk_586 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_587 (by omega) (by omega))))
              else
                (if h : i < 395519 then (if h : i < 393934 then checkRangeFast_sound ch2B_vext_chk_588 (by omega) (by omega) else (if h : i < 394772 then checkRangeFast_sound ch2B_vext_chk_589 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_590 (by omega) (by omega))) else (if h : i < 396517 then checkRangeFast_sound ch2B_vext_chk_591 (by omega) (by omega) else (if h : i < 397194 then checkRangeFast_sound ch2B_vext_chk_592 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_593 (by omega) (by omega))))
          else
            if h : i < 406807 then
              if h : i < 402579 then
                (if h : i < 400341 then (if h : i < 398788 then checkRangeFast_sound ch2B_vext_chk_594 (by omega) (by omega) else (if h : i < 399576 then checkRangeFast_sound ch2B_vext_chk_595 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_596 (by omega) (by omega))) else (if h : i < 401151 then checkRangeFast_sound ch2B_vext_chk_597 (by omega) (by omega) else (if h : i < 401872 then checkRangeFast_sound ch2B_vext_chk_598 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_599 (by omega) (by omega))))
              else
                (if h : i < 404646 then (if h : i < 403306 then checkRangeFast_sound ch2B_vext_chk_600 (by omega) (by omega) else (if h : i < 403980 then checkRangeFast_sound ch2B_vext_chk_601 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_602 (by omega) (by omega))) else (if h : i < 405289 then checkRangeFast_sound ch2B_vext_chk_603 (by omega) (by omega) else (if h : i < 406084 then checkRangeFast_sound ch2B_vext_chk_604 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_605 (by omega) (by omega))))
            else
              if h : i < 411562 then
                (if h : i < 409261 then (if h : i < 407622 then checkRangeFast_sound ch2B_vext_chk_606 (by omega) (by omega) else (if h : i < 408350 then checkRangeFast_sound ch2B_vext_chk_607 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_608 (by omega) (by omega))) else (if h : i < 409951 then checkRangeFast_sound ch2B_vext_chk_609 (by omega) (by omega) else (if h : i < 410747 then checkRangeFast_sound ch2B_vext_chk_610 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_611 (by omega) (by omega))))
              else
                (if h : i < 413971 then (if h : i < 412287 then checkRangeFast_sound ch2B_vext_chk_612 (by omega) (by omega) else (if h : i < 413075 then checkRangeFast_sound ch2B_vext_chk_613 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_614 (by omega) (by omega))) else (if h : i < 414704 then checkRangeFast_sound ch2B_vext_chk_615 (by omega) (by omega) else (if h : i < 415427 then checkRangeFast_sound ch2B_vext_chk_616 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_617 (by omega) (by omega))))
        else
          if h : i < 434820 then
            if h : i < 424782 then
              if h : i < 420495 then
                (if h : i < 418360 then (if h : i < 416819 then checkRangeFast_sound ch2B_vext_chk_618 (by omega) (by omega) else (if h : i < 417544 then checkRangeFast_sound ch2B_vext_chk_619 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_620 (by omega) (by omega))) else (if h : i < 419163 then checkRangeFast_sound ch2B_vext_chk_621 (by omega) (by omega) else (if h : i < 419854 then checkRangeFast_sound ch2B_vext_chk_622 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_623 (by omega) (by omega))))
              else
                (if h : i < 422634 then (if h : i < 421267 then checkRangeFast_sound ch2B_vext_chk_624 (by omega) (by omega) else (if h : i < 421949 then checkRangeFast_sound ch2B_vext_chk_625 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_626 (by omega) (by omega))) else (if h : i < 423336 then checkRangeFast_sound ch2B_vext_chk_627 (by omega) (by omega) else (if h : i < 424039 then checkRangeFast_sound ch2B_vext_chk_628 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_629 (by omega) (by omega))))
            else
              if h : i < 429861 then
                (if h : i < 427174 then (if h : i < 425549 then checkRangeFast_sound ch2B_vext_chk_630 (by omega) (by omega) else (if h : i < 426438 then checkRangeFast_sound ch2B_vext_chk_631 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_632 (by omega) (by omega))) else (if h : i < 428056 then checkRangeFast_sound ch2B_vext_chk_633 (by omega) (by omega) else (if h : i < 428865 then checkRangeFast_sound ch2B_vext_chk_634 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_635 (by omega) (by omega))))
              else
                (if h : i < 432400 then (if h : i < 430753 then checkRangeFast_sound ch2B_vext_chk_636 (by omega) (by omega) else (if h : i < 431474 then checkRangeFast_sound ch2B_vext_chk_637 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_638 (by omega) (by omega))) else (if h : i < 433325 then checkRangeFast_sound ch2B_vext_chk_639 (by omega) (by omega) else (if h : i < 434052 then checkRangeFast_sound ch2B_vext_chk_640 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_641 (by omega) (by omega))))
          else
            if h : i < 443934 then
              if h : i < 439440 then
                (if h : i < 437271 then (if h : i < 435586 then checkRangeFast_sound ch2B_vext_chk_642 (by omega) (by omega) else (if h : i < 436438 then checkRangeFast_sound ch2B_vext_chk_643 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_644 (by omega) (by omega))) else (if h : i < 437939 then checkRangeFast_sound ch2B_vext_chk_645 (by omega) (by omega) else (if h : i < 438745 then checkRangeFast_sound ch2B_vext_chk_646 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_647 (by omega) (by omega))))
              else
                (if h : i < 441645 then (if h : i < 440072 then checkRangeFast_sound ch2B_vext_chk_648 (by omega) (by omega) else (if h : i < 440808 then checkRangeFast_sound ch2B_vext_chk_649 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_650 (by omega) (by omega))) else (if h : i < 442492 then checkRangeFast_sound ch2B_vext_chk_651 (by omega) (by omega) else (if h : i < 443235 then checkRangeFast_sound ch2B_vext_chk_652 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_653 (by omega) (by omega))))
            else
              if h : i < 448279 then
                (if h : i < 446199 then (if h : i < 444797 then checkRangeFast_sound ch2B_vext_chk_654 (by omega) (by omega) else (if h : i < 445488 then checkRangeFast_sound ch2B_vext_chk_655 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_656 (by omega) (by omega))) else (if h : i < 446928 then checkRangeFast_sound ch2B_vext_chk_657 (by omega) (by omega) else (if h : i < 447693 then checkRangeFast_sound ch2B_vext_chk_658 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_659 (by omega) (by omega))))
              else
                (if h : i < 450437 then (if h : i < 449045 then checkRangeFast_sound ch2B_vext_chk_660 (by omega) (by omega) else (if h : i < 449743 then checkRangeFast_sound ch2B_vext_chk_661 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_662 (by omega) (by omega))) else (if h : i < 451217 then checkRangeFast_sound ch2B_vext_chk_663 (by omega) (by omega) else (if h : i < 451986 then checkRangeFast_sound ch2B_vext_chk_664 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_665 (by omega) (by omega))))
      else
        if h : i < 488718 then
          if h : i < 471327 then
            if h : i < 461978 then
              if h : i < 457485 then
                (if h : i < 455114 then (if h : i < 453540 then checkRangeFast_sound ch2B_vext_chk_666 (by omega) (by omega) else (if h : i < 454322 then checkRangeFast_sound ch2B_vext_chk_667 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_668 (by omega) (by omega))) else (if h : i < 455958 then checkRangeFast_sound ch2B_vext_chk_669 (by omega) (by omega) else (if h : i < 456731 then checkRangeFast_sound ch2B_vext_chk_670 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_671 (by omega) (by omega))))
              else
                (if h : i < 459645 then (if h : i < 458229 then checkRangeFast_sound ch2B_vext_chk_672 (by omega) (by omega) else (if h : i < 458926 then checkRangeFast_sound ch2B_vext_chk_673 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_674 (by omega) (by omega))) else (if h : i < 460458 then checkRangeFast_sound ch2B_vext_chk_675 (by omega) (by omega) else (if h : i < 461255 then checkRangeFast_sound ch2B_vext_chk_676 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_677 (by omega) (by omega))))
            else
              if h : i < 466349 then
                (if h : i < 464193 then (if h : i < 462682 then checkRangeFast_sound ch2B_vext_chk_678 (by omega) (by omega) else (if h : i < 463497 then checkRangeFast_sound ch2B_vext_chk_679 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_680 (by omega) (by omega))) else (if h : i < 464942 then checkRangeFast_sound ch2B_vext_chk_681 (by omega) (by omega) else (if h : i < 465624 then checkRangeFast_sound ch2B_vext_chk_682 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_683 (by omega) (by omega))))
              else
                (if h : i < 468787 then (if h : i < 467120 then checkRangeFast_sound ch2B_vext_chk_684 (by omega) (by omega) else (if h : i < 467948 then checkRangeFast_sound ch2B_vext_chk_685 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_686 (by omega) (by omega))) else (if h : i < 469576 then checkRangeFast_sound ch2B_vext_chk_687 (by omega) (by omega) else (if h : i < 470469 then checkRangeFast_sound ch2B_vext_chk_688 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_689 (by omega) (by omega))))
          else
            if h : i < 481064 then
              if h : i < 476442 then
                (if h : i < 473839 then (if h : i < 472320 then checkRangeFast_sound ch2B_vext_chk_690 (by omega) (by omega) else (if h : i < 473074 then checkRangeFast_sound ch2B_vext_chk_691 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_692 (by omega) (by omega))) else (if h : i < 474834 then checkRangeFast_sound ch2B_vext_chk_693 (by omega) (by omega) else (if h : i < 475726 then checkRangeFast_sound ch2B_vext_chk_694 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_695 (by omega) (by omega))))
              else
                (if h : i < 478861 then (if h : i < 477218 then checkRangeFast_sound ch2B_vext_chk_696 (by omega) (by omega) else (if h : i < 477990 then checkRangeFast_sound ch2B_vext_chk_697 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_698 (by omega) (by omega))) else (if h : i < 479660 then checkRangeFast_sound ch2B_vext_chk_699 (by omega) (by omega) else (if h : i < 480307 then checkRangeFast_sound ch2B_vext_chk_700 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_701 (by omega) (by omega))))
            else
              if h : i < 484808 then
                (if h : i < 482844 then (if h : i < 481653 then checkRangeFast_sound ch2B_vext_chk_702 (by omega) (by omega) else (if h : i < 482150 then checkRangeFast_sound ch2B_vext_chk_703 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_704 (by omega) (by omega))) else (if h : i < 483420 then checkRangeFast_sound ch2B_vext_chk_705 (by omega) (by omega) else (if h : i < 484153 then checkRangeFast_sound ch2B_vext_chk_706 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_707 (by omega) (by omega))))
              else
                (if h : i < 486746 then (if h : i < 485312 then checkRangeFast_sound ch2B_vext_chk_708 (by omega) (by omega) else (if h : i < 486132 then checkRangeFast_sound ch2B_vext_chk_709 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_710 (by omega) (by omega))) else (if h : i < 487338 then checkRangeFast_sound ch2B_vext_chk_711 (by omega) (by omega) else (if h : i < 488043 then checkRangeFast_sound ch2B_vext_chk_712 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_713 (by omega) (by omega))))
        else
          if h : i < 506538 then
            if h : i < 497458 then
              if h : i < 493113 then
                (if h : i < 490905 then (if h : i < 489297 then checkRangeFast_sound ch2B_vext_chk_714 (by omega) (by omega) else (if h : i < 490039 then checkRangeFast_sound ch2B_vext_chk_715 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_716 (by omega) (by omega))) else (if h : i < 491754 then checkRangeFast_sound ch2B_vext_chk_717 (by omega) (by omega) else (if h : i < 492438 then checkRangeFast_sound ch2B_vext_chk_718 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_719 (by omega) (by omega))))
              else
                (if h : i < 495405 then (if h : i < 493954 then checkRangeFast_sound ch2B_vext_chk_720 (by omega) (by omega) else (if h : i < 494730 then checkRangeFast_sound ch2B_vext_chk_721 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_722 (by omega) (by omega))) else (if h : i < 495932 then checkRangeFast_sound ch2B_vext_chk_723 (by omega) (by omega) else (if h : i < 496552 then checkRangeFast_sound ch2B_vext_chk_724 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_725 (by omega) (by omega))))
            else
              if h : i < 501778 then
                (if h : i < 499629 then (if h : i < 498199 then checkRangeFast_sound ch2B_vext_chk_726 (by omega) (by omega) else (if h : i < 498823 then checkRangeFast_sound ch2B_vext_chk_727 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_728 (by omega) (by omega))) else (if h : i < 500361 then checkRangeFast_sound ch2B_vext_chk_729 (by omega) (by omega) else (if h : i < 501085 then checkRangeFast_sound ch2B_vext_chk_730 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_731 (by omega) (by omega))))
              else
                (if h : i < 504003 then (if h : i < 502564 then checkRangeFast_sound ch2B_vext_chk_732 (by omega) (by omega) else (if h : i < 503287 then checkRangeFast_sound ch2B_vext_chk_733 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_734 (by omega) (by omega))) else (if h : i < 504844 then checkRangeFast_sound ch2B_vext_chk_735 (by omega) (by omega) else (if h : i < 505639 then checkRangeFast_sound ch2B_vext_chk_736 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_737 (by omega) (by omega))))
          else
            if h : i < 516373 then
              if h : i < 511446 then
                (if h : i < 508843 then (if h : i < 507285 then checkRangeFast_sound ch2B_vext_chk_738 (by omega) (by omega) else (if h : i < 508045 then checkRangeFast_sound ch2B_vext_chk_739 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_740 (by omega) (by omega))) else (if h : i < 509691 then checkRangeFast_sound ch2B_vext_chk_741 (by omega) (by omega) else (if h : i < 510586 then checkRangeFast_sound ch2B_vext_chk_742 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_743 (by omega) (by omega))))
              else
                (if h : i < 513969 then (if h : i < 512272 then checkRangeFast_sound ch2B_vext_chk_744 (by omega) (by omega) else (if h : i < 513106 then checkRangeFast_sound ch2B_vext_chk_745 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_746 (by omega) (by omega))) else (if h : i < 514790 then checkRangeFast_sound ch2B_vext_chk_747 (by omega) (by omega) else (if h : i < 515484 then checkRangeFast_sound ch2B_vext_chk_748 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_749 (by omega) (by omega))))
            else
              if h : i < 521252 then
                (if h : i < 518857 then (if h : i < 517214 then checkRangeFast_sound ch2B_vext_chk_750 (by omega) (by omega) else (if h : i < 518071 then checkRangeFast_sound ch2B_vext_chk_751 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_752 (by omega) (by omega))) else (if h : i < 519661 then checkRangeFast_sound ch2B_vext_chk_753 (by omega) (by omega) else (if h : i < 520409 then checkRangeFast_sound ch2B_vext_chk_754 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_755 (by omega) (by omega))))
              else
                (if h : i < 523716 then (if h : i < 522064 then checkRangeFast_sound ch2B_vext_chk_756 (by omega) (by omega) else (if h : i < 522863 then checkRangeFast_sound ch2B_vext_chk_757 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_758 (by omega) (by omega))) else (if h : i < 524549 then checkRangeFast_sound ch2B_vext_chk_759 (by omega) (by omega) else (if h : i < 525322 then checkRangeFast_sound ch2B_vext_chk_760 (by omega) (by omega) else checkRangeFast_sound ch2B_vext_chk_761 (by omega) (by omega))))

private theorem ch2B_init_all : ∀ i < 112, (ch2B_checkInitOne) i = true := fun i hi =>
  if h : i < 54 then
    if h : i < 24 then
      (if h : i < 12 then (if h : i < 6 then checkRangeFast_sound ch2B_init_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2B_init_chk_1 (by omega) (by omega)) else (if h : i < 18 then checkRangeFast_sound ch2B_init_chk_2 (by omega) (by omega) else checkRangeFast_sound ch2B_init_chk_3 (by omega) (by omega)))
    else
      (if h : i < 36 then (if h : i < 30 then checkRangeFast_sound ch2B_init_chk_4 (by omega) (by omega) else checkRangeFast_sound ch2B_init_chk_5 (by omega) (by omega)) else (if h : i < 42 then checkRangeFast_sound ch2B_init_chk_6 (by omega) (by omega) else (if h : i < 48 then checkRangeFast_sound ch2B_init_chk_7 (by omega) (by omega) else checkRangeFast_sound ch2B_init_chk_8 (by omega) (by omega))))
  else
    if h : i < 84 then
      (if h : i < 66 then (if h : i < 60 then checkRangeFast_sound ch2B_init_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2B_init_chk_10 (by omega) (by omega)) else (if h : i < 72 then checkRangeFast_sound ch2B_init_chk_11 (by omega) (by omega) else (if h : i < 78 then checkRangeFast_sound ch2B_init_chk_12 (by omega) (by omega) else checkRangeFast_sound ch2B_init_chk_13 (by omega) (by omega))))
    else
      (if h : i < 96 then (if h : i < 90 then checkRangeFast_sound ch2B_init_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2B_init_chk_15 (by omega) (by omega)) else (if h : i < 102 then checkRangeFast_sound ch2B_init_chk_16 (by omega) (by omega) else (if h : i < 107 then checkRangeFast_sound ch2B_init_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2B_init_chk_18 (by omega) (by omega))))

private theorem ch2B_init3_all : ∀ i < 112, (ch2B_checkInit3One) i = true := fun i hi =>
  if h : i < 54 then
    if h : i < 24 then
      (if h : i < 12 then (if h : i < 6 then checkRangeFast_sound ch2B_init3_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2B_init3_chk_1 (by omega) (by omega)) else (if h : i < 18 then checkRangeFast_sound ch2B_init3_chk_2 (by omega) (by omega) else checkRangeFast_sound ch2B_init3_chk_3 (by omega) (by omega)))
    else
      (if h : i < 36 then (if h : i < 30 then checkRangeFast_sound ch2B_init3_chk_4 (by omega) (by omega) else checkRangeFast_sound ch2B_init3_chk_5 (by omega) (by omega)) else (if h : i < 42 then checkRangeFast_sound ch2B_init3_chk_6 (by omega) (by omega) else (if h : i < 48 then checkRangeFast_sound ch2B_init3_chk_7 (by omega) (by omega) else checkRangeFast_sound ch2B_init3_chk_8 (by omega) (by omega))))
  else
    if h : i < 84 then
      (if h : i < 66 then (if h : i < 60 then checkRangeFast_sound ch2B_init3_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2B_init3_chk_10 (by omega) (by omega)) else (if h : i < 72 then checkRangeFast_sound ch2B_init3_chk_11 (by omega) (by omega) else (if h : i < 78 then checkRangeFast_sound ch2B_init3_chk_12 (by omega) (by omega) else checkRangeFast_sound ch2B_init3_chk_13 (by omega) (by omega))))
    else
      (if h : i < 96 then (if h : i < 90 then checkRangeFast_sound ch2B_init3_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2B_init3_chk_15 (by omega) (by omega)) else (if h : i < 102 then checkRangeFast_sound ch2B_init3_chk_16 (by omega) (by omega) else (if h : i < 107 then checkRangeFast_sound ch2B_init3_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2B_init3_chk_18 (by omega) (by omega))))

private theorem ch2B_edge_all : ∀ i < 4534, (ch2B_checkEdgeOne) i = true := fun i hi =>
  if h : i < 2171 then
    if h : i < 1033 then
      if h : i < 494 then
        if h : i < 216 then
          (if h : i < 130 then (if h : i < 100 then checkRangeFast_sound ch2B_edge_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_1 (by omega) (by omega)) else (if h : i < 137 then checkRangeFast_sound ch2B_edge_chk_2 (by omega) (by omega) else (if h : i < 144 then checkRangeFast_sound ch2B_edge_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_4 (by omega) (by omega))))
        else
          (if h : i < 381 then (if h : i < 275 then checkRangeFast_sound ch2B_edge_chk_5 (by omega) (by omega) else (if h : i < 319 then checkRangeFast_sound ch2B_edge_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_7 (by omega) (by omega))) else (if h : i < 388 then checkRangeFast_sound ch2B_edge_chk_8 (by omega) (by omega) else (if h : i < 446 then checkRangeFast_sound ch2B_edge_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_10 (by omega) (by omega))))
      else
        if h : i < 813 then
          (if h : i < 638 then (if h : i < 538 then checkRangeFast_sound ch2B_edge_chk_11 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_12 (by omega) (by omega)) else (if h : i < 662 then checkRangeFast_sound ch2B_edge_chk_13 (by omega) (by omega) else (if h : i < 734 then checkRangeFast_sound ch2B_edge_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_15 (by omega) (by omega))))
        else
          (if h : i < 904 then (if h : i < 820 then checkRangeFast_sound ch2B_edge_chk_16 (by omega) (by omega) else (if h : i < 827 then checkRangeFast_sound ch2B_edge_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_18 (by omega) (by omega))) else (if h : i < 947 then checkRangeFast_sound ch2B_edge_chk_19 (by omega) (by omega) else (if h : i < 976 then checkRangeFast_sound ch2B_edge_chk_20 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_21 (by omega) (by omega))))
    else
      if h : i < 1538 then
        if h : i < 1255 then
          (if h : i < 1113 then (if h : i < 1082 then checkRangeFast_sound ch2B_edge_chk_22 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_23 (by omega) (by omega)) else (if h : i < 1170 then checkRangeFast_sound ch2B_edge_chk_24 (by omega) (by omega) else (if h : i < 1226 then checkRangeFast_sound ch2B_edge_chk_25 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_26 (by omega) (by omega))))
        else
          (if h : i < 1380 then (if h : i < 1298 then checkRangeFast_sound ch2B_edge_chk_27 (by omega) (by omega) else (if h : i < 1331 then checkRangeFast_sound ch2B_edge_chk_28 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_29 (by omega) (by omega))) else (if h : i < 1430 then checkRangeFast_sound ch2B_edge_chk_30 (by omega) (by omega) else (if h : i < 1528 then checkRangeFast_sound ch2B_edge_chk_31 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_32 (by omega) (by omega))))
      else
        if h : i < 1861 then
          (if h : i < 1637 then (if h : i < 1608 then checkRangeFast_sound ch2B_edge_chk_33 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_34 (by omega) (by omega)) else (if h : i < 1679 then checkRangeFast_sound ch2B_edge_chk_35 (by omega) (by omega) else (if h : i < 1763 then checkRangeFast_sound ch2B_edge_chk_36 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_37 (by omega) (by omega))))
        else
          (if h : i < 2028 then (if h : i < 1902 then checkRangeFast_sound ch2B_edge_chk_38 (by omega) (by omega) else (if h : i < 1958 then checkRangeFast_sound ch2B_edge_chk_39 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_40 (by omega) (by omega))) else (if h : i < 2074 then checkRangeFast_sound ch2B_edge_chk_41 (by omega) (by omega) else (if h : i < 2130 then checkRangeFast_sound ch2B_edge_chk_42 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_43 (by omega) (by omega))))
  else
    if h : i < 3484 then
      if h : i < 2821 then
        if h : i < 2500 then
          (if h : i < 2288 then (if h : i < 2226 then checkRangeFast_sound ch2B_edge_chk_44 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_45 (by omega) (by omega)) else (if h : i < 2371 then checkRangeFast_sound ch2B_edge_chk_46 (by omega) (by omega) else (if h : i < 2445 then checkRangeFast_sound ch2B_edge_chk_47 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_48 (by omega) (by omega))))
        else
          (if h : i < 2654 then (if h : i < 2572 then checkRangeFast_sound ch2B_edge_chk_49 (by omega) (by omega) else (if h : i < 2585 then checkRangeFast_sound ch2B_edge_chk_50 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_51 (by omega) (by omega))) else (if h : i < 2737 then checkRangeFast_sound ch2B_edge_chk_52 (by omega) (by omega) else (if h : i < 2752 then checkRangeFast_sound ch2B_edge_chk_53 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_54 (by omega) (by omega))))
      else
        if h : i < 3236 then
          (if h : i < 3001 then (if h : i < 2904 then checkRangeFast_sound ch2B_edge_chk_55 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_56 (by omega) (by omega)) else (if h : i < 3084 then checkRangeFast_sound ch2B_edge_chk_57 (by omega) (by omega) else (if h : i < 3181 then checkRangeFast_sound ch2B_edge_chk_58 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_59 (by omega) (by omega))))
        else
          (if h : i < 3359 then (if h : i < 3293 then checkRangeFast_sound ch2B_edge_chk_60 (by omega) (by omega) else (if h : i < 3319 then checkRangeFast_sound ch2B_edge_chk_61 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_62 (by omega) (by omega))) else (if h : i < 3399 then checkRangeFast_sound ch2B_edge_chk_63 (by omega) (by omega) else (if h : i < 3424 then checkRangeFast_sound ch2B_edge_chk_64 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_65 (by omega) (by omega))))
    else
      if h : i < 3997 then
        if h : i < 3641 then
          (if h : i < 3546 then (if h : i < 3509 then checkRangeFast_sound ch2B_edge_chk_66 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_67 (by omega) (by omega)) else (if h : i < 3570 then checkRangeFast_sound ch2B_edge_chk_68 (by omega) (by omega) else (if h : i < 3602 then checkRangeFast_sound ch2B_edge_chk_69 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_70 (by omega) (by omega))))
        else
          (if h : i < 3864 then (if h : i < 3734 then checkRangeFast_sound ch2B_edge_chk_71 (by omega) (by omega) else (if h : i < 3813 then checkRangeFast_sound ch2B_edge_chk_72 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_73 (by omega) (by omega))) else (if h : i < 3909 then checkRangeFast_sound ch2B_edge_chk_74 (by omega) (by omega) else (if h : i < 3946 then checkRangeFast_sound ch2B_edge_chk_75 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_76 (by omega) (by omega))))
      else
        if h : i < 4226 then
          (if h : i < 4089 then (if h : i < 4046 then checkRangeFast_sound ch2B_edge_chk_77 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_78 (by omega) (by omega)) else (if h : i < 4146 then checkRangeFast_sound ch2B_edge_chk_79 (by omega) (by omega) else (if h : i < 4179 then checkRangeFast_sound ch2B_edge_chk_80 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_81 (by omega) (by omega))))
        else
          (if h : i < 4354 then (if h : i < 4259 then checkRangeFast_sound ch2B_edge_chk_82 (by omega) (by omega) else (if h : i < 4307 then checkRangeFast_sound ch2B_edge_chk_83 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_84 (by omega) (by omega))) else (if h : i < 4386 then checkRangeFast_sound ch2B_edge_chk_85 (by omega) (by omega) else (if h : i < 4463 then checkRangeFast_sound ch2B_edge_chk_86 (by omega) (by omega) else checkRangeFast_sound ch2B_edge_chk_87 (by omega) (by omega))))

theorem ch2B_closedOK (iid : Nat) : (ch2B_table iid).closedOK = true := by
  unfold ch2B_table ch2B_nodePool
  apply mkFixTableV2_closedOK ch2B_vecs0 ch2B_pools0 ch2B_stbl_all ch2B_vst_all ch2B_pe_all
  intro g1 hg1
  have hc : ch2B_clusterOf iid < ch2B_K := Nat.mod_lt _ (by decide)
  have hidx : ch2B_clusterOf iid * ch2B_NG + g1 < ch2B_K * ch2B_NG := by
    have h1 : (ch2B_clusterOf iid + 1) * ch2B_NG ≤ ch2B_K * ch2B_NG := Nat.mul_le_mul_right ch2B_NG hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hn := ch2B_node_all (ch2B_clusterOf iid * ch2B_NG + g1) hidx
  unfold ch2B_checkNodeAll at hn
  have hdiv : (ch2B_clusterOf iid * ch2B_NG + g1) / ch2B_NG = ch2B_clusterOf iid := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < ch2B_NG), Nat.div_eq_of_lt hg1, Nat.add_zero]
  have hmod : (ch2B_clusterOf iid * ch2B_NG + g1) % ch2B_NG = g1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg1]
  simpa only [hdiv, hmod] using hn

private lemma ch2B_rawCode_inj {ph1 ph2 lm1 lm2 rm1 rm2 : Nat} {lf1 lf2 p1 p2 : Bool} {s1 s2 : FrozenState}
    (hlm1 : lm1 ≤ 19) (hlm2 : lm2 ≤ 19) (hrm1 : rm1 ≤ 19) (hrm2 : rm2 ≤ 19)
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
  have hlf : lf1 = lf2 := by revert hblf; dsimp only [blf1, blf2]; cases lf1 <;> cases lf2 <;> decide
  have hp : p1 = p2 := by revert hbp; dsimp only [bp1, bp2]; cases p1 <;> cases p2 <;> decide
  have hm : s1.merged = s2.merged := by revert hbm; dsimp only [bm1, bm2]; cases s1.merged <;> cases s2.merged <;> decide
  have hrn : s1.reqNext = s2.reqNext := by revert hbr; dsimp only [br1, br2]; cases s1.reqNext <;> cases s2.reqNext <;> decide
  have hlb : s1.leftBusy = s2.leftBusy := by revert hbl; dsimp only [bl1, bl2]; cases s1.leftBusy <;> cases s2.leftBusy <;> decide
  rcases s1 with ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11⟩
  rcases s2 with ⟨y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11⟩
  dsimp only at hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  subst hph hlm hrm hlf hp hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ch2B_decode_pre {lm : Nat} {s : FrozenState}
    (hlt : ch2B_gidPre lm s < ch2B_NG) (hlm : lm ≤ 19) (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) :
    let g := ch2B_gidPre lm s
    ch2B_gPh.get g = 0 ∧ ch2B_gLm.get g = lm ∧ capAge s = ch2B_gFS.get g := by
  set g := ch2B_gidPre lm s
  have hinv := bsearchT16_24_sound hlt
  have hm := ch2B_meta_all g hlt; unfold ch2B_checkMetaOne at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨_, hlm'⟩, hrm'⟩, hcntb'⟩, haglo'⟩, haghi'⟩, hceq'⟩ := hm.1.1
  have hcd : ch2B_rawCode 0 lm 0 false false (capAge s) =
      ch2B_rawCode (ch2B_gPh.get g) (ch2B_gLm.get g) (ch2B_gRm.get g) (ch2B_gLf.get g) (ch2B_gP1x.get g) (ch2B_gFS.get g) :=
    hinv.symm.trans hceq'.symm
  obtain ⟨e1, e2, _, _, _, e6⟩ := ch2B_rawCode_inj hlm hlm' (by omega) hrm'
    (cap2CntInv_capAge hcnt) (cap2CntInv_of_bool hcntb') (by unfold capAge; dsimp; omega) ⟨haglo', haghi'⟩ hcd
  exact ⟨e1.symm, e2.symm, e6⟩

theorem ch2B_decode_post {lm rm : Nat} {lf p1x : Bool} {s : FrozenState}
    (hlt : ch2B_gidPost lm rm lf p1x s < ch2B_NG) (hlm : lm ≤ 19) (hrm : rm ≤ 19)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) :
    let g := ch2B_gidPost lm rm lf p1x s
    ch2B_gPh.get g = 1 ∧ ch2B_gLm.get g = lm ∧ ch2B_gRm.get g = rm ∧
    ch2B_gLf.get g = lf ∧ ch2B_gP1x.get g = p1x ∧ stripLB s = ch2B_gFS.get g := by
  set g := ch2B_gidPost lm rm lf p1x s
  have hinv := bsearchT16_24_sound hlt
  have hm := ch2B_meta_all g hlt; unfold ch2B_checkMetaOne at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨⟨⟨_, hlm'⟩, hrm'⟩, hcntb'⟩, haglo'⟩, haghi'⟩, hceq'⟩ := hm.1.1
  have hcd : ch2B_rawCode 1 lm rm lf p1x (stripLB s) =
      ch2B_rawCode (ch2B_gPh.get g) (ch2B_gLm.get g) (ch2B_gRm.get g) (ch2B_gLf.get g) (ch2B_gP1x.get g) (ch2B_gFS.get g) :=
    hinv.symm.trans hceq'.symm
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ch2B_rawCode_inj hlm hlm' hrm hrm'
    (cap2CntInv_stripLB hcnt) (cap2CntInv_of_bool hcntb') (by unfold stripLB; dsimp; omega) ⟨haglo', haghi'⟩ hcd
  exact ⟨e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6⟩

theorem ch2B_step_pre_cont {iid lm : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hlt : ch2B_gidPre lm s < ch2B_NG) (hlm : lm < 19) (hc : c ≠ .st3)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) (htot0 : s.total = 0)
    (htr : (b, s') ∈ frozenTransitions 2 s (lm + 1) c) (htot' : s'.total ≤ 1) :
    ch2B_gidPre (lm + 1) s' < ch2B_NG ∧ (Cap2CntInv s' ∧ -1 ≤ s'.age) ∧
    (ch2B_gidPre lm s, ch2B_gidPre (lm + 1) s', b.params s c) ∈ (ch2B_table iid).edges := by
  obtain ⟨hph, hlm_eq, hs_eq⟩ := ch2B_decode_pre hlt (by omega) hcnt hag
  set g := ch2B_gidPre lm s
  have hm := ch2B_meta_all g hlt; unfold ch2B_checkMetaOne at hm
  simp only [Bool.and_eq_true, hph, beq_self_eq_true, ↓reduceIte] at hm
  have hcont := hm.1.2.2
  have htot_g : (ch2B_gFS.get g).total = 0 := by rw [← hs_eq, capAge_total]; exact htot0
  simp only [hlm_eq, hlm, htot_g, beq_self_eq_true, decide_true] at hcont
  obtain ⟨hcnt', _⟩ := cap2CntInv_of_frozenTransitions2 htr
  have hage' := frozenTransitions_age_ge_neg1 hag htr
  obtain ⟨b', s'', htr_ca, hpar_eq, _, hca_eq⟩ := frozenTransitions_capAge_lift htr
  have htr' : (b', s'') ∈ frozenTransitions 2 (ch2B_gFS.get g) (lm + 1) c := by rw [← hs_eq]; exact htr_ca
  have h1 := List.all_eq_true.mp hcont c (mem_allCols5 hc)
  have h2 := List.all_eq_true.mp h1 (b', s'') htr'
  have htot'' : s''.total ≤ 1 := by
    have := congrArg FrozenState.total hca_eq; rw [capAge_total, capAge_total] at this; omega
  simp only [htot'', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  have hgid_eq : ch2B_gidPre (lm + 1) s' = ch2B_gidPre (lm + 1) s'' := by unfold ch2B_gidPre; rw [hca_eq]
  refine ⟨hgid_eq ▸ h2.1, ⟨hcnt', hage'⟩, ?_⟩
  obtain ⟨er, her_mem, her_ok⟩ := List.any_eq_true.mp h2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at her_ok
  have her_eq : er = (ch2B_gidPre (lm + 1) s', er.2) := Prod.ext (her_ok.1.trans hgid_eq.symm) rfl
  have hp_eq : ch2B_rcps.get er.2 = b.params s c := by rw [her_ok.2, ← hs_eq, hpar_eq]
  rw [← hp_eq]; exact mkFixTableV2_mem_edges hlt (her_eq ▸ her_mem)

theorem ch2B_step_pre_to_post {iid lm : Nat} {s s' : FrozenState} {b : FrozenBranch}
    (hlt : ch2B_gidPre lm s < ch2B_NG) (hlm : lm ≤ 19)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age)
    (htr : (b, s') ∈ frozenTransitions 2 s (lm + 1) .st3)
    (hreach : ch2B_rmLimP1 lm (decide (2 ≤ lm) && !s.leftBusy && decide (s.inOneX.val ≠ 1)) ≠ 0) :
    let lf_raw := decide (2 ≤ lm) && !s.leftBusy && decide (s.inOneX.val ≠ 1)
    ch2B_gidPost lm 0 lf_raw false s' < ch2B_NG ∧ (Cap2CntInv s' ∧ -1 ≤ s'.age) ∧
    (ch2B_gidPre lm s, ch2B_gidPost lm 0 lf_raw false s', b.params s .st3) ∈ (ch2B_table iid).edges := by
  obtain ⟨hph, hlm_eq, hs_eq⟩ := ch2B_decode_pre hlt hlm hcnt hag
  set g := ch2B_gidPre lm s
  have hm := ch2B_meta_all g hlt; unfold ch2B_checkMetaOne at hm
  simp only [Bool.and_eq_true, hph, beq_self_eq_true, ↓reduceIte] at hm
  have hst3 := hm.1.2.1.2
  obtain ⟨hcnt', _⟩ := cap2CntInv_of_frozenTransitions2 htr
  have hage' := frozenTransitions_age_ge_neg1 hag htr
  obtain ⟨b', s'', htr_ca, hpar_eq, _, hca_eq⟩ := frozenTransitions_capAge_lift htr
  have htr' : (b', s'') ∈ frozenTransitions 2 (ch2B_gFS.get g) (ch2B_gLm.get g + 1) .st3 := by
    rw [hlm_eq, ← hs_eq]; exact htr_ca
  have h2 := List.all_eq_true.mp hst3 (b', s'') htr'
  have hlf_eq : (decide (2 ≤ ch2B_gLm.get g) && !(ch2B_gFS.get g).leftBusy && decide ((ch2B_gFS.get g).inOneX.val ≠ 1)) =
      (decide (2 ≤ lm) && !s.leftBusy && decide (s.inOneX.val ≠ 1)) := by
    rw [hlm_eq, ← hs_eq]; rfl
  have hne0 : (ch2B_rmLimP1 (ch2B_gLm.get g) (decide (2 ≤ ch2B_gLm.get g) && !(ch2B_gFS.get g).leftBusy && decide ((ch2B_gFS.get g).inOneX.val ≠ 1)) == 0) = false := by
    rw [hlf_eq, hlm_eq]; exact beq_false_of_ne hreach
  simp only [hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  have hsl_eq : stripLB s'' = stripLB s' := by
    rcases s' with ⟨a1,b1,c1,d1,e1,f1,g1,h1',ox1,ag1,ar1⟩
    rcases s'' with ⟨a2,b2,c2,d2,e2,f2,g2,h2',ox2,ag2,ar2⟩
    unfold capAge at hca_eq; injection hca_eq with e1' e2' e3' e4' e5' e6' e7' e8' e9' e10' e11'
    subst e1' e2' e3' e4' e5' e6' e7' e8' e9' e11'; unfold stripLB; simp [e10']
  have hgid_eq : ch2B_gidPost lm 0 (decide (2 ≤ lm) && !s.leftBusy && decide (s.inOneX.val ≠ 1)) false s' =
      ch2B_gidPost (ch2B_gLm.get g) 0 (decide (2 ≤ ch2B_gLm.get g) && !(ch2B_gFS.get g).leftBusy && decide ((ch2B_gFS.get g).inOneX.val ≠ 1)) false s'' := by
    rw [hlf_eq, hlm_eq]; unfold ch2B_gidPost; rw [hsl_eq]
  refine ⟨hgid_eq ▸ h2.1, ⟨hcnt', hage'⟩, ?_⟩
  obtain ⟨er, her_mem, her_ok⟩ := List.any_eq_true.mp h2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at her_ok
  have her_eq : er = (ch2B_gidPost lm 0 (decide (2 ≤ lm) && !s.leftBusy && decide (s.inOneX.val ≠ 1)) false s', er.2) := Prod.ext (her_ok.1.trans hgid_eq.symm) rfl
  have hp_eq : ch2B_rcps.get er.2 = b.params s .st3 := by rw [her_ok.2, ← hs_eq, hpar_eq]
  rw [← hp_eq]; exact mkFixTableV2_mem_edges hlt (her_eq ▸ her_mem)

theorem ch2B_step_post {iid lm rm : Nat} {lf p1x : Bool} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch}
    (hlt : ch2B_gidPost lm rm lf p1x s < ch2B_NG) (hlm : lm ≤ 19) (hrm_lt : rm + 1 < ch2B_rmLimP1 lm lf)
    (hrm_le : rm ≤ 19) (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age)
    (hc : rm = 0 ∨ c ≠ .st3)
    (htr : (b, s') ∈ frozenTransitions 2 s (lm + rm + 2) c)
    (hallow : ch2B_postAllowed rm p1x s c b = true) :
    let np1x := ch2B_nextP1x rm p1x s c
    ch2B_gidPost lm (rm + 1) lf np1x s' < ch2B_NG ∧ (Cap2CntInv s' ∧ -1 ≤ s'.age) ∧
    (ch2B_gidPost lm rm lf p1x s, ch2B_gidPost lm (rm + 1) lf np1x s', b.params s c) ∈ (ch2B_table iid).edges := by
  obtain ⟨hph, hlm_eq, hrm_eq, hlf_eq, hp1x_eq, hs_eq⟩ := ch2B_decode_post hlt hlm hrm_le hcnt hag
  set g := ch2B_gidPost lm rm lf p1x s
  have hm := ch2B_meta_all g hlt; unfold ch2B_checkMetaOne at hm
  simp only [Bool.and_eq_true, hph, beq_self_eq_true, ↓reduceIte] at hm
  have hpost := hm.2
  rw [hlm_eq, hrm_eq, hlf_eq] at hpost
  simp only [hrm_lt, ↓reduceIte] at hpost
  obtain ⟨hcnt', _⟩ := cap2CntInv_of_frozenTransitions2 htr
  have hage' := frozenTransitions_age_ge_neg1 hag htr
  obtain ⟨b', s'', htr_sl, hpar_eq, hbud_eq, hsl_eq⟩ := frozenTransitions_stripLB_lift htr
  have huS_eq : b'.uS = b.uS := congrArg RunColParams.uS hpar_eq
  have htr' : (b', s'') ∈ frozenTransitions 2 (ch2B_gFS.get g) (lm + rm + 2) c := by rw [← hs_eq]; exact htr_sl
  have hc_mem : c ∈ (if rm == 0 then allCols6 else allCols5) := by
    rcases hc with rfl | hne
    · simp [mem_allCols6]
    · split_ifs; exact mem_allCols6 c; exact mem_allCols5 hne
  have h1 := List.all_eq_true.mp hpost c hc_mem
  have h2 := List.all_eq_true.mp h1 (b', s'') htr'
  have hbud2_s60 : b.budget = .two → b.set60 = false ∧ b'.set60 = false := by
    intro hb2
    have hmem1 : b ∈ frozenBranches s (lm + rm + 2) c := by
      unfold frozenTransitions at htr; split_ifs at htr
      · simp only [List.mem_map, List.mem_filter] at htr; obtain ⟨b0, ⟨hm0, _⟩, hp0⟩ := htr; exact (Prod.mk.inj hp0).1 ▸ hm0
      · simp at htr
    have hmem2 : b' ∈ frozenBranches (stripLB s) (lm + rm + 2) c := by
      unfold frozenTransitions at htr_sl; split_ifs at htr_sl
      · simp only [List.mem_map, List.mem_filter] at htr_sl; obtain ⟨b0, ⟨hm0, _⟩, hp0⟩ := htr_sl; exact (Prod.mk.inj hp0).1 ▸ hm0
      · simp at htr_sl
    have haux : ∀ (x : FrozenState) (bx : FrozenBranch), bx ∈ frozenBranches x (lm + rm + 2) c → bx.budget = .two → bx.set60 = false := by
      intro x bx hbx hbx2; unfold frozenBranches at hbx; dsimp only at hbx
      split_ifs at hbx <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hbx
      all_goals (rcases hbx with rfl | rfl | rfl <;> first | rfl | cases hbx2)
    exact ⟨haux s b hmem1 hb2, haux (stripLB s) b' hmem2 (hbud_eq.trans hb2)⟩
  have hallow' : ch2B_postAllowed rm (ch2B_gP1x.get g) (ch2B_gFS.get g) c b' = true := by
    rw [hp1x_eq, ← hs_eq]; unfold ch2B_postAllowed at hallow ⊢
    by_cases hlt2 : rm < 2
    · simp only [hlt2, ↓reduceIte]
    · simp only [hlt2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hallow ⊢
      simp only [stripLB, hbud_eq, huS_eq]
      refine ⟨⟨⟨⟨hallow.1.1.1.1, hallow.1.1.1.2⟩, hallow.1.1.2⟩, ?_⟩, hallow.2⟩
      cases hbud : b.budget with
      | two => have h0 := hbud2_s60 hbud; have := hallow.1.2; simp only [hbud, h0.1, h0.2, decide_true, Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false] at this ⊢
      | absent => have := hallow.1.2; simp only [hbud, reduceCtorEq, decide_false, Bool.false_and, Bool.not_false, Bool.and_true] at this ⊢; exact this
      | three => have := hallow.1.2; simp only [hbud, reduceCtorEq, decide_false, Bool.false_and, Bool.not_false, Bool.and_true] at this ⊢; exact this
  simp only [hallow', ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
  have hnp1x : ch2B_nextP1x rm (ch2B_gP1x.get g) (ch2B_gFS.get g) c = ch2B_nextP1x rm p1x s c := by
    rw [hp1x_eq, ← hs_eq]; rfl
  have hgid_eq : ch2B_gidPost lm (rm + 1) lf (ch2B_nextP1x rm p1x s c) s' =
      ch2B_gidPost lm (rm + 1) lf (ch2B_nextP1x rm (ch2B_gP1x.get g) (ch2B_gFS.get g) c) s'' := by
    rw [hnp1x]; unfold ch2B_gidPost; rw [hsl_eq]
  refine ⟨hgid_eq ▸ h2.1, ⟨hcnt', hage'⟩, ?_⟩
  obtain ⟨er, her_mem, her_ok⟩ := List.any_eq_true.mp h2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at her_ok
  have her_eq : er = (ch2B_gidPost lm (rm + 1) lf (ch2B_nextP1x rm p1x s c) s', er.2) := Prod.ext (her_ok.1.trans hgid_eq.symm) rfl
  have hp_eq : ch2B_rcps.get er.2 = b.params s c := by rw [her_ok.2, ← hs_eq, hpar_eq]
  rw [← hp_eq]; exact mkFixTableV2_mem_edges hlt (her_eq ▸ her_mem)

theorem ch2B_init_std {iid : Nat} (hi : iid < ch2B_Ninp)
    {P13 : List DP13} {tL_in : Bool} (hpin : poolGet (ch2B_inpPin.get iid) = (.std P13, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) :
    let g0 := if c1 = .st3 then ch2B_gidPost 0 0 false false (frozenInit .st3) else ch2B_gidPre 1 (frozenInit c1)
    g0 < ch2B_NG ∧
    poolLeBool DP10.leBool ((ch2B_table iid).poolAt g0)
      (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt
        (poolPrepNonM1 tL_in true (ch2B_inpFirst.get iid) (ch2B_inpEm.get iid) P13)) = true := by
  have hlift : ∀ (pid : Nat) (f : DP13 → DP10),
      P13.all (fun d => (ch2B_pools.get pid).any (fun vid => DP10.leBool (decodeVecI ch2B_stMap (ch2B_vecs.get vid)) (f d))) = true →
      P13.all (fun d => (decodePoolI ch2B_stMap ch2B_vecs (ch2B_pools.get pid)).any (fun w => DP10.leBool w (f d))) = true := by
    intro pid f hf; rw [List.all_eq_true]; intro d hd
    obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hf d hd)
    rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI ch2B_stMap (ch2B_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, hle⟩
  have hch0 : ∀ d : DP13, (if tL_in = true then d.chargeXp 0 else d) = d := fun d => by cases tL_in <;> rfl
  by_cases h3 : c1 = .st3
  · subst h3; simp only [↓reduceIte]
    have hc := ch2B_init3_all iid hi; unfold ch2B_checkInit3One at hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨hc.1, ?_⟩; rw [ch2B_table, mkFixTableV2_poolAt hc.1]
    by_cases h0 : ch2B_nodePool iid (ch2B_gidPost 0 0 false false (frozenInit .st3)) = 0
    · rw [h0, ch2B_pools0]; exact poolLeBool_sink_poolI ch2B_vecs0 _
    · have h2 := hc.2; simp only [beq_iff_eq, h0, ↓reduceIte, hpin, hch0] at h2
      unfold poolPrepNonM1
      simp only [Bool.not_true, Bool.and_false]
      cases hcl : (!ch2B_inpFirst.get iid && ch2B_inpEm.get iid != 1)
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier; apply poolLeBool_paretoMap_fast_dp10; exact hlift _ _ h2
      · simp only [hcl, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier poolCloseS13; apply poolLeBool_paretoMap2_fast; exact hlift _ _ h2
  · simp only [h3, ↓reduceIte]
    have hc := ch2B_init_all iid hi; unfold ch2B_checkInitOne at hc
    have h1' := List.all_eq_true.mp hc c1 (mem_allCols5 h3)
    have hne1 : (c1 == .st1L) = false := beq_false_of_ne h1
    simp only [hne1, Bool.false_eq_true, ↓reduceIte] at h1'
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1'
    refine ⟨h1'.1, ?_⟩; rw [ch2B_table, mkFixTableV2_poolAt h1'.1]
    by_cases h0 : ch2B_nodePool iid (ch2B_gidPre 1 (frozenInit c1)) = 0
    · rw [h0, ch2B_pools0]; exact poolLeBool_sink_poolI ch2B_vecs0 _
    · have h2 := h1'.2; simp only [beq_iff_eq, h0, ↓reduceIte, hpin, hch0] at h2
      unfold poolPrepNonM1
      simp only [Bool.not_true, Bool.and_false]
      cases hcl : (!ch2B_inpFirst.get iid && ch2B_inpEm.get iid != 1)
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier; apply poolLeBool_paretoMap_fast_dp10; exact hlift _ _ h2
      · simp only [hcl, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier poolCloseS13; apply poolLeBool_paretoMap2_fast; exact hlift _ _ h2

theorem ch2B_init_m1 {iid : Nat} (hi : iid < ch2B_Ninp)
    {P14 : List DP14} {tL_in : Bool} (hpin : poolGet (ch2B_inpPin.get iid) = (.m1 P14, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) :
    let g0 := if c1 = .st3 then ch2B_gidPost 0 0 false false (frozenInit .st3) else ch2B_gidPre 1 (frozenInit c1)
    g0 < ch2B_NG ∧
    poolLeBool DP10.leBool ((ch2B_table iid).poolAt g0)
      (poolInitRunFromM1 (ch2B_inpEm.get iid == 2) c1.hasL (decide (c1 = .st2)) c1.qExt
        (if c1 = .st2 then 1 else 2) P14) = true := by
  have hlift : ∀ (pid : Nat) (f : DP14 → DP10),
      P14.all (fun d => (ch2B_pools.get pid).any (fun vid => DP10.leBool (decodeVecI ch2B_stMap (ch2B_vecs.get vid)) (f d))) = true →
      P14.all (fun d => (decodePoolI ch2B_stMap ch2B_vecs (ch2B_pools.get pid)).any (fun w => DP10.leBool w (f d))) = true := by
    intro pid f hf; rw [List.all_eq_true]; intro d hd
    obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hf d hd)
    rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI ch2B_stMap (ch2B_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, hle⟩
  by_cases h3 : c1 = .st3
  · subst h3; simp only [↓reduceIte]
    have hc := ch2B_init3_all iid hi; unfold ch2B_checkInit3One at hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨hc.1, ?_⟩; rw [ch2B_table, mkFixTableV2_poolAt hc.1]
    by_cases h0 : ch2B_nodePool iid (ch2B_gidPost 0 0 false false (frozenInit .st3)) = 0
    · rw [h0, ch2B_pools0]; exact poolLeBool_sink_poolI ch2B_vecs0 _
    · have h2 := hc.2; simp only [beq_iff_eq, h0, ↓reduceIte, hpin] at h2
      unfold poolInitRunFromM1; exact poolLeBool_paretoMap_fast_dp10 (hlift _ _ h2)
  · simp only [h3, ↓reduceIte]
    have hc := ch2B_init_all iid hi; unfold ch2B_checkInitOne at hc
    have h1' := List.all_eq_true.mp hc c1 (mem_allCols5 h3)
    have hne1 : (c1 == .st1L) = false := beq_false_of_ne h1
    simp only [hne1, Bool.false_eq_true, ↓reduceIte] at h1'
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1'
    refine ⟨h1'.1, ?_⟩; rw [ch2B_table, mkFixTableV2_poolAt h1'.1]
    by_cases h0 : ch2B_nodePool iid (ch2B_gidPre 1 (frozenInit c1)) = 0
    · rw [h0, ch2B_pools0]; exact poolLeBool_sink_poolI ch2B_vecs0 _
    · have h2 := h1'.2; simp only [beq_iff_eq, h0, ↓reduceIte, hpin] at h2
      have his2 : (c1 == V10ColState.st2) = decide (c1 = .st2) := by cases c1 <;> rfl
      simp only [his2] at h2; unfold poolInitRunFromM1; exact poolLeBool_paretoMap_fast_dp10 (hlift _ _ h2)

private lemma ch2B_extByVExt_sound {kind p1 pout : Nat} {m2 : Bool} {s : FrozenState}
    (hk : kind ≤ 2) (hpout : pout < ch2B_NoutMax)
    (hcov : checkPoolExtByVExt ch2B_Mv ch2B_pools ch2B_vExt (ch2B_specId kind m2 s) p1 pout = true) :
    (kind = 0 → poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 0
        (decodePoolI ch2B_stMap ch2B_vecs (ch2B_pools.get p1))) = true) ∧
    (kind = 1 → poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 true 0
        (decodePoolI ch2B_stMap ch2B_vecs (ch2B_pools.get p1))) = true) ∧
    (kind = 2 → poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToM1In m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3
        (decodePoolI ch2B_stMap ch2B_vecs (ch2B_pools.get p1))) = true) := by
  have hpout_ok := ch2B_outPool_all pout hpout; unfold ch2B_checkOutPoolOne at hpout_ok
  set sp := ch2B_specId kind m2 s
  have hsp_all : ∀ k ≤ 2, ∀ b0 b1 b2 b3 b4 b5 : Bool,
      let sp' := (((((k * 2 + (if b0 then 1 else 0)) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)) * 2 + (if b4 then 1 else 0)) * 2 + (if b5 then 1 else 0)
      sp' < 192 ∧ ((sp' % 2) == 1) = b5 ∧ (((sp' / 2) % 2) == 1) = b4 ∧ ((((sp' / 2) / 2) % 2) == 1) = b3 ∧
      (((((sp' / 2) / 2) / 2) % 2) == 1) = b2 ∧ ((((((sp' / 2) / 2) / 2) / 2) % 2) == 1) = b1 ∧
      (((((((sp' / 2) / 2) / 2) / 2) / 2) % 2) == 1) = b0 ∧ ((((((sp' / 2) / 2) / 2) / 2) / 2) / 2) = k := by
    intro k hk' b0 b1 b2 b3 b4 b5
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
  obtain ⟨hsp_lt, h5, h4, h3, h2, h1, h0, hkd⟩ := hsp_all kind hk m2 s.prev.is3 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
  have hrow := ch2B_exttbl_all sp hsp_lt; unfold ch2B_checkExtTblRow at hrow; dsimp only at hrow
  have h5' : ((sp % 2) == 1) = s.merged := h5
  have h4' : (((sp / 2) % 2) == 1) = s.prev.hasL := h4
  have h3' : ((((sp / 2) / 2) % 2) == 1) = s.prev.hasR := h3
  have h2' : (((((sp / 2) / 2) / 2) % 2) == 1) = s.prevPrev.hasR := h2
  have h1' : ((((((sp / 2) / 2) / 2) / 2) % 2) == 1) = s.prev.is3 := h1
  have h0' : (((((((sp / 2) / 2) / 2) / 2) / 2) % 2) == 1) = m2 := h0
  have hkd' : ((((((sp / 2) / 2) / 2) / 2) / 2) / 2) = kind := hkd
  rw [h5', h4', h3', h2', h1', h0', hkd'] at hrow
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hrow; exact poolExtFrontierByVExt_sound hpout_ok ch2B_vext_all hcov hrow
  · subst h1; simp only [Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrow; exact poolExtFrontierByVExt_sound hpout_ok ch2B_vext_all hcov hrow
  · subst h2; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hrow; exact poolExtM1InByVExt_sound hpout_ok ch2B_vext_all hcov hrow

theorem ch2B_edge_sound {eid : Nat} (heid : eid < 4534)
    {pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hcid : ch2B_isCid cid = true) :
    let iid := ch2B_edgeIid.get eid
    iid < ch2B_Ninp ∧ ch2B_inpPin.get iid = pid_in ∧ ch2B_inpEm.get iid = em_in ∧
    ch2B_inpFirst.get iid = is_first ∧
    ∃ A : List DP13, poolGet pid_out = (.std A, true) ∧
      ∀ g ∈ ch2B_tgtNodes.get (cid - 254),
        let s := ch2B_gFS.get g
        let m2 := decide (1 ≤ ch2B_gLm.get g + ch2B_gRm.get g)
        g < ch2B_NG →
        (em_out = 0 → poolLeBool DP13.leBool A
          (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 0
            ((ch2B_table iid).poolAt g)) = true) ∧
        (em_out = 1 → poolLeBool DP13.leBool A
          (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 true 0
            ((ch2B_table iid).poolAt g)) = true) ∧
        (em_out = 2 → poolLeBool DP13.leBool A
          (poolExtractRunToM1In m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3
            ((ch2B_table iid).poolAt g)) = true) := by
  have hc := ch2B_edge_all eid heid
  unfold ch2B_checkEdgeOne at hc; rw [he] at hc; dsimp only at hc
  simp only [hcid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hiid, hpout_lt⟩, hpin⟩, hem⟩, hisf⟩, hokOut⟩ := hc.1
  have hokTgt := hc.2
  cases hpo : poolGet pid_out with
  | mk jp tLo =>
    cases jp with
    | m1 _ => rw [hpo] at hokOut; cases hokOut
    | std A =>
      cases tLo with
      | false => rw [hpo] at hokOut; cases hokOut
      | true =>
        have hA : poolGetStd13 pid_out = A := by unfold poolGetStd13; rw [hpo]
        refine ⟨hiid, hpin, hem, hisf, A, rfl, fun g hg_mem hg_lt => ?_⟩
        have h1 := List.all_eq_true.mp hokTgt g hg_mem
        have hne_p : ch2B_nodePool (ch2B_edgeIid.get eid) g ≠ 0 := fun h0 => by simp [h0] at h1
        simp only [hne_p, ↓reduceIte] at h1
        set kind : Nat := if em_out = 2 then 2 else if em_out = 1 then 1 else 0
        have hkind_le : kind ≤ 2 := by change (if em_out = 2 then 2 else if em_out = 1 then 1 else 0) ≤ 2; split_ifs <;> omega
        have hres := ch2B_extByVExt_sound hkind_le hpout_lt h1
        rw [hA] at hres; rw [ch2B_table, mkFixTableV2_poolAt hg_lt]
        refine ⟨fun h0 => hres.1 (by simp [kind, h0]), fun h1' => hres.2.1 (by simp [kind, h1']), fun h2' => hres.2.2 (by simp [kind, h2'])⟩

theorem ch2B_close0Pool_ok : closeJuncPoolNonNeg (.std ch2B_close0Pool) true 0 = true := Eq.refl true

theorem ch2B_close_rm2_age_lt2 {g : Nat} (hg_lt : g < ch2B_NG) (hg_mem : g ∈ ch2B_closeNodes) :
    let s := ch2B_gFS.get g
    let m2 := decide (1 ≤ ch2B_gLm.get g + ch2B_gRm.get g)
    poolLeBool DP13.leBool ch2B_close0Pool
      (poolExtractRunToFrontier m2 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged s.prev.is3 false 0
        ((ch2B_table 0).poolAt g)) = true := by
  have hc := ch2B_closeNodes_ok; unfold ch2B_checkCloseNodesAll at hc
  simp only [Bool.and_eq_true] at hc
  have h1 := List.all_eq_true.mp hc.2 g hg_mem
  by_cases hp0 : (ch2B_nodePool 0 g == 0) = true
  · simp [hp0] at h1
  · simp only [hp0, Bool.false_eq_true, ↓reduceIte] at h1
    set s := ch2B_gFS.get g
    set m2 := decide (1 ≤ ch2B_gLm.get g + ch2B_gRm.get g)
    set sp := ch2B_specId 0 m2 s
    have hsp_all : ∀ b0 b1 b2 b3 b4 b5 : Bool,
        let sp' := (((((0 * 2 + (if b0 then 1 else 0)) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)) * 2 + (if b4 then 1 else 0)) * 2 + (if b5 then 1 else 0)
        sp' < 192 ∧ ((sp' % 2) == 1) = b5 ∧ (((sp' / 2) % 2) == 1) = b4 ∧ ((((sp' / 2) / 2) % 2) == 1) = b3 ∧
        (((((sp' / 2) / 2) / 2) % 2) == 1) = b2 ∧ ((((((sp' / 2) / 2) / 2) / 2) % 2) == 1) = b1 ∧
        (((((((sp' / 2) / 2) / 2) / 2) / 2) % 2) == 1) = b0 ∧ ((((((sp' / 2) / 2) / 2) / 2) / 2) / 2) = 0 := by
      intro b0 b1 b2 b3 b4 b5; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
    obtain ⟨hsp_lt, h5, h4, h3, h2, h1', h0, hkd⟩ := hsp_all m2 s.prev.is3 s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
    have hrow := ch2B_exttbl_all sp hsp_lt; unfold ch2B_checkExtTblRow at hrow; dsimp only at hrow
    have h5' : ((sp % 2) == 1) = s.merged := h5
    have h4' : (((sp / 2) % 2) == 1) = s.prev.hasL := h4
    have h3' : ((((sp / 2) / 2) % 2) == 1) = s.prev.hasR := h3
    have h2' : (((((sp / 2) / 2) / 2) % 2) == 1) = s.prevPrev.hasR := h2
    have h1'' : ((((((sp / 2) / 2) / 2) / 2) % 2) == 1) = s.prev.is3 := h1'
    have h0' : (((((((sp / 2) / 2) / 2) / 2) / 2) % 2) == 1) = m2 := h0
    have hkd' : ((((((sp / 2) / 2) / 2) / 2) / 2) / 2) = 0 := hkd
    rw [h5', h4', h3', h2', h1'', h0', hkd'] at hrow
    simp only [beq_self_eq_true, ↓reduceIte] at hrow
    rw [ch2B_table, mkFixTableV2_poolAt hg_lt]
    exact poolExtFrontierByVExt_sound ch2B_closePool_ok ch2B_vext_all h1 hrow

theorem ch2B_tgt_complete {g : Nat} (hg : g < ch2B_NG) :
    ch2B_checkTgtOne g = true :=
  ch2B_tgt_all g hg

end Erdos1066.Lower19_72.CertRuleCh2B
