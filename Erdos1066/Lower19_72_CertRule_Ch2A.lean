module

public import Erdos1066.Lower19_72_CertRule_Ch2A_Chk0
public import Erdos1066.Lower19_72_CertRule_Ch2A_Chk1
public import Erdos1066.Lower19_72_CertRule_Ch2A_Chk2
public import Erdos1066.Lower19_72_CertRule_Ch2A_Chk3

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleCh2A

open Erdos1066.Lower19_72.DP
open Erdos1066.Lower19_72.DPM1 (DP14)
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
open Erdos1066.Lower19_72.CertRuleNat
open Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleFastV2

set_option linter.unreachableTactic false
set_option maxRecDepth 200000

private theorem ch2A_meta_all : ∀ i < 17258, (ch2A_checkMetaOne) i = true := fun i hi =>
  if h : i < 8634 then
    if h : i < 4322 then
      if h : i < 1965 then
        (if h : i < 786 then (if h : i < 393 then checkRangeFast_sound ch2A_meta_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_1 (by omega) (by omega)) else (if h : i < 1179 then checkRangeFast_sound ch2A_meta_chk_2 (by omega) (by omega) else (if h : i < 1572 then checkRangeFast_sound ch2A_meta_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_4 (by omega) (by omega))))
      else
        (if h : i < 3144 then (if h : i < 2358 then checkRangeFast_sound ch2A_meta_chk_5 (by omega) (by omega) else (if h : i < 2751 then checkRangeFast_sound ch2A_meta_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_7 (by omega) (by omega))) else (if h : i < 3537 then checkRangeFast_sound ch2A_meta_chk_8 (by omega) (by omega) else (if h : i < 3930 then checkRangeFast_sound ch2A_meta_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_10 (by omega) (by omega))))
    else
      if h : i < 6282 then
        (if h : i < 5106 then (if h : i < 4714 then checkRangeFast_sound ch2A_meta_chk_11 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_12 (by omega) (by omega)) else (if h : i < 5498 then checkRangeFast_sound ch2A_meta_chk_13 (by omega) (by omega) else (if h : i < 5890 then checkRangeFast_sound ch2A_meta_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_15 (by omega) (by omega))))
      else
        (if h : i < 7458 then (if h : i < 6674 then checkRangeFast_sound ch2A_meta_chk_16 (by omega) (by omega) else (if h : i < 7066 then checkRangeFast_sound ch2A_meta_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_18 (by omega) (by omega))) else (if h : i < 7850 then checkRangeFast_sound ch2A_meta_chk_19 (by omega) (by omega) else (if h : i < 8242 then checkRangeFast_sound ch2A_meta_chk_20 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_21 (by omega) (by omega))))
  else
    if h : i < 12946 then
      if h : i < 10594 then
        (if h : i < 9418 then (if h : i < 9026 then checkRangeFast_sound ch2A_meta_chk_22 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_23 (by omega) (by omega)) else (if h : i < 9810 then checkRangeFast_sound ch2A_meta_chk_24 (by omega) (by omega) else (if h : i < 10202 then checkRangeFast_sound ch2A_meta_chk_25 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_26 (by omega) (by omega))))
      else
        (if h : i < 11770 then (if h : i < 10986 then checkRangeFast_sound ch2A_meta_chk_27 (by omega) (by omega) else (if h : i < 11378 then checkRangeFast_sound ch2A_meta_chk_28 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_29 (by omega) (by omega))) else (if h : i < 12162 then checkRangeFast_sound ch2A_meta_chk_30 (by omega) (by omega) else (if h : i < 12554 then checkRangeFast_sound ch2A_meta_chk_31 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_32 (by omega) (by omega))))
    else
      if h : i < 14906 then
        (if h : i < 13730 then (if h : i < 13338 then checkRangeFast_sound ch2A_meta_chk_33 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_34 (by omega) (by omega)) else (if h : i < 14122 then checkRangeFast_sound ch2A_meta_chk_35 (by omega) (by omega) else (if h : i < 14514 then checkRangeFast_sound ch2A_meta_chk_36 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_37 (by omega) (by omega))))
      else
        (if h : i < 16082 then (if h : i < 15298 then checkRangeFast_sound ch2A_meta_chk_38 (by omega) (by omega) else (if h : i < 15690 then checkRangeFast_sound ch2A_meta_chk_39 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_40 (by omega) (by omega))) else (if h : i < 16474 then checkRangeFast_sound ch2A_meta_chk_41 (by omega) (by omega) else (if h : i < 16866 then checkRangeFast_sound ch2A_meta_chk_42 (by omega) (by omega) else checkRangeFast_sound ch2A_meta_chk_43 (by omega) (by omega))))

private theorem ch2A_tgt_all : ∀ i < 17258, (ch2A_checkTgtOne) i = true := fun i hi =>
  if h : i < 8634 then
    if h : i < 3925 then
      (if h : i < 1570 then (if h : i < 785 then checkRangeFast_sound ch2A_tgt_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2A_tgt_chk_1 (by omega) (by omega)) else (if h : i < 2355 then checkRangeFast_sound ch2A_tgt_chk_2 (by omega) (by omega) else (if h : i < 3140 then checkRangeFast_sound ch2A_tgt_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2A_tgt_chk_4 (by omega) (by omega))))
    else
      (if h : i < 6280 then (if h : i < 4710 then checkRangeFast_sound ch2A_tgt_chk_5 (by omega) (by omega) else (if h : i < 5495 then checkRangeFast_sound ch2A_tgt_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2A_tgt_chk_7 (by omega) (by omega))) else (if h : i < 7065 then checkRangeFast_sound ch2A_tgt_chk_8 (by omega) (by omega) else (if h : i < 7850 then checkRangeFast_sound ch2A_tgt_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2A_tgt_chk_10 (by omega) (by omega))))
  else
    if h : i < 12554 then
      (if h : i < 10202 then (if h : i < 9418 then checkRangeFast_sound ch2A_tgt_chk_11 (by omega) (by omega) else checkRangeFast_sound ch2A_tgt_chk_12 (by omega) (by omega)) else (if h : i < 10986 then checkRangeFast_sound ch2A_tgt_chk_13 (by omega) (by omega) else (if h : i < 11770 then checkRangeFast_sound ch2A_tgt_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2A_tgt_chk_15 (by omega) (by omega))))
    else
      (if h : i < 14906 then (if h : i < 13338 then checkRangeFast_sound ch2A_tgt_chk_16 (by omega) (by omega) else (if h : i < 14122 then checkRangeFast_sound ch2A_tgt_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2A_tgt_chk_18 (by omega) (by omega))) else (if h : i < 15690 then checkRangeFast_sound ch2A_tgt_chk_19 (by omega) (by omega) else (if h : i < 16474 then checkRangeFast_sound ch2A_tgt_chk_20 (by omega) (by omega) else checkRangeFast_sound ch2A_tgt_chk_21 (by omega) (by omega))))

private theorem ch2A_outPool_all : ∀ i < 2539, (ch2A_checkOutPoolOne) i = true := fun i hi =>
  if h : i < 1155 then
    (if h : i < 462 then (if h : i < 231 then checkRangeFast_sound ch2A_outPool_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2A_outPool_chk_1 (by omega) (by omega)) else (if h : i < 693 then checkRangeFast_sound ch2A_outPool_chk_2 (by omega) (by omega) else (if h : i < 924 then checkRangeFast_sound ch2A_outPool_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2A_outPool_chk_4 (by omega) (by omega))))
  else
    (if h : i < 1848 then (if h : i < 1386 then checkRangeFast_sound ch2A_outPool_chk_5 (by omega) (by omega) else (if h : i < 1617 then checkRangeFast_sound ch2A_outPool_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2A_outPool_chk_7 (by omega) (by omega))) else (if h : i < 2079 then checkRangeFast_sound ch2A_outPool_chk_8 (by omega) (by omega) else (if h : i < 2309 then checkRangeFast_sound ch2A_outPool_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2A_outPool_chk_10 (by omega) (by omega))))

private theorem ch2A_stbl_all : ∀ i < 30, (checkStepTblRow ch2A_stMap ch2A_rcps ch2A_stepTbl ch2A_Ns) i = true := fun i hi =>
  (if h : i < 16 then (if h : i < 8 then checkRangeFast_sound ch2A_stbl_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2A_stbl_chk_1 (by omega) (by omega)) else (if h : i < 23 then checkRangeFast_sound ch2A_stbl_chk_2 (by omega) (by omega) else checkRangeFast_sound ch2A_stbl_chk_3 (by omega) (by omega)))

private theorem ch2A_exttbl_all : ∀ i < 48, (ch2A_checkExtTblRow) i = true := fun i hi =>
  (if h : i < 24 then (if h : i < 12 then checkRangeFast_sound ch2A_exttbl_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2A_exttbl_chk_1 (by omega) (by omega)) else (if h : i < 36 then checkRangeFast_sound ch2A_exttbl_chk_2 (by omega) (by omega) else checkRangeFast_sound ch2A_exttbl_chk_3 (by omega) (by omega)))

private theorem ch2A_vst_all_0 : ∀ i < 52827, (checkVStepAt ch2A_Ns ch2A_Nrcp ch2A_vecs ch2A_stepTbl ch2A_vStep) i = true := fun i hi =>
      if h : i < 22371 then
        if h : i < 9739 then
          if h : i < 4127 then
            if h : i < 1851 then
              if h : i < 894 then
                if h : i < 385 then
                  (if h : i < 205 then (if h : i < 92 then (if h : i < 41 then checkRangeFast_sound ch2A_vst_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1 (by omega) (by omega)) else (if h : i < 139 then checkRangeFast_sound ch2A_vst_chk_2 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_3 (by omega) (by omega))) else (if h : i < 261 then (if h : i < 231 then checkRangeFast_sound ch2A_vst_chk_4 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_5 (by omega) (by omega)) else (if h : i < 324 then checkRangeFast_sound ch2A_vst_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_7 (by omega) (by omega))))
                else
                  if h : i < 577 then
                    (if h : i < 484 then (if h : i < 449 then checkRangeFast_sound ch2A_vst_chk_8 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_9 (by omega) (by omega)) else (if h : i < 520 then checkRangeFast_sound ch2A_vst_chk_10 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_11 (by omega) (by omega)))
                  else
                    (if h : i < 711 then (if h : i < 656 then checkRangeFast_sound ch2A_vst_chk_12 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_13 (by omega) (by omega)) else (if h : i < 771 then checkRangeFast_sound ch2A_vst_chk_14 (by omega) (by omega) else (if h : i < 854 then checkRangeFast_sound ch2A_vst_chk_15 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_16 (by omega) (by omega))))
              else
                if h : i < 1372 then
                  (if h : i < 1138 then (if h : i < 995 then (if h : i < 941 then checkRangeFast_sound ch2A_vst_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_18 (by omega) (by omega)) else (if h : i < 1059 then checkRangeFast_sound ch2A_vst_chk_19 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_20 (by omega) (by omega))) else (if h : i < 1237 then (if h : i < 1204 then checkRangeFast_sound ch2A_vst_chk_21 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_22 (by omega) (by omega)) else (if h : i < 1313 then checkRangeFast_sound ch2A_vst_chk_23 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_24 (by omega) (by omega))))
                else
                  if h : i < 1558 then
                    (if h : i < 1457 then (if h : i < 1435 then checkRangeFast_sound ch2A_vst_chk_25 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_26 (by omega) (by omega)) else (if h : i < 1509 then checkRangeFast_sound ch2A_vst_chk_27 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_28 (by omega) (by omega)))
                  else
                    (if h : i < 1695 then (if h : i < 1618 then checkRangeFast_sound ch2A_vst_chk_29 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_30 (by omega) (by omega)) else (if h : i < 1763 then checkRangeFast_sound ch2A_vst_chk_31 (by omega) (by omega) else (if h : i < 1812 then checkRangeFast_sound ch2A_vst_chk_32 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_33 (by omega) (by omega))))
            else
              if h : i < 2923 then
                if h : i < 2290 then
                  (if h : i < 2089 then (if h : i < 1976 then (if h : i < 1913 then checkRangeFast_sound ch2A_vst_chk_34 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_35 (by omega) (by omega)) else (if h : i < 2036 then checkRangeFast_sound ch2A_vst_chk_36 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_37 (by omega) (by omega))) else (if h : i < 2161 then (if h : i < 2119 then checkRangeFast_sound ch2A_vst_chk_38 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_39 (by omega) (by omega)) else (if h : i < 2218 then checkRangeFast_sound ch2A_vst_chk_40 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_41 (by omega) (by omega))))
                else
                  if h : i < 2615 then
                    (if h : i < 2459 then (if h : i < 2357 then checkRangeFast_sound ch2A_vst_chk_42 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_43 (by omega) (by omega)) else (if h : i < 2552 then checkRangeFast_sound ch2A_vst_chk_44 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_45 (by omega) (by omega)))
                  else
                    (if h : i < 2722 then (if h : i < 2671 then checkRangeFast_sound ch2A_vst_chk_46 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_47 (by omega) (by omega)) else (if h : i < 2800 then checkRangeFast_sound ch2A_vst_chk_48 (by omega) (by omega) else (if h : i < 2856 then checkRangeFast_sound ch2A_vst_chk_49 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_50 (by omega) (by omega))))
              else
                if h : i < 3545 then
                  if h : i < 3136 then
                    (if h : i < 3027 then (if h : i < 3004 then checkRangeFast_sound ch2A_vst_chk_51 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_52 (by omega) (by omega)) else (if h : i < 3070 then checkRangeFast_sound ch2A_vst_chk_53 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_54 (by omega) (by omega)))
                  else
                    (if h : i < 3247 then (if h : i < 3197 then checkRangeFast_sound ch2A_vst_chk_55 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_56 (by omega) (by omega)) else (if h : i < 3318 then checkRangeFast_sound ch2A_vst_chk_57 (by omega) (by omega) else (if h : i < 3454 then checkRangeFast_sound ch2A_vst_chk_58 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_59 (by omega) (by omega))))
                else
                  if h : i < 3776 then
                    (if h : i < 3690 then (if h : i < 3609 then checkRangeFast_sound ch2A_vst_chk_60 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_61 (by omega) (by omega)) else (if h : i < 3736 then checkRangeFast_sound ch2A_vst_chk_62 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_63 (by omega) (by omega)))
                  else
                    (if h : i < 3940 then (if h : i < 3873 then checkRangeFast_sound ch2A_vst_chk_64 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_65 (by omega) (by omega)) else (if h : i < 3994 then checkRangeFast_sound ch2A_vst_chk_66 (by omega) (by omega) else (if h : i < 4059 then checkRangeFast_sound ch2A_vst_chk_67 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_68 (by omega) (by omega))))
          else
            if h : i < 6718 then
              if h : i < 5355 then
                if h : i < 4570 then
                  (if h : i < 4300 then (if h : i < 4193 then (if h : i < 4170 then checkRangeFast_sound ch2A_vst_chk_69 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_70 (by omega) (by omega)) else (if h : i < 4239 then checkRangeFast_sound ch2A_vst_chk_71 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_72 (by omega) (by omega))) else (if h : i < 4416 then (if h : i < 4355 then checkRangeFast_sound ch2A_vst_chk_73 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_74 (by omega) (by omega)) else (if h : i < 4473 then checkRangeFast_sound ch2A_vst_chk_75 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_76 (by omega) (by omega))))
                else
                  if h : i < 4973 then
                    (if h : i < 4795 then (if h : i < 4636 then checkRangeFast_sound ch2A_vst_chk_77 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_78 (by omega) (by omega)) else (if h : i < 4898 then checkRangeFast_sound ch2A_vst_chk_79 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_80 (by omega) (by omega)))
                  else
                    (if h : i < 5096 then (if h : i < 5051 then checkRangeFast_sound ch2A_vst_chk_81 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_82 (by omega) (by omega)) else (if h : i < 5151 then checkRangeFast_sound ch2A_vst_chk_83 (by omega) (by omega) else (if h : i < 5253 then checkRangeFast_sound ch2A_vst_chk_84 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_85 (by omega) (by omega))))
              else
                if h : i < 5884 then
                  (if h : i < 5655 then (if h : i < 5489 then (if h : i < 5411 then checkRangeFast_sound ch2A_vst_chk_86 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_87 (by omega) (by omega)) else (if h : i < 5572 then checkRangeFast_sound ch2A_vst_chk_88 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_89 (by omega) (by omega))) else (if h : i < 5760 then (if h : i < 5713 then checkRangeFast_sound ch2A_vst_chk_90 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_91 (by omega) (by omega)) else (if h : i < 5815 then checkRangeFast_sound ch2A_vst_chk_92 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_93 (by omega) (by omega))))
                else
                  if h : i < 6110 then
                    (if h : i < 5977 then (if h : i < 5949 then checkRangeFast_sound ch2A_vst_chk_94 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_95 (by omega) (by omega)) else (if h : i < 6037 then checkRangeFast_sound ch2A_vst_chk_96 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_97 (by omega) (by omega)))
                  else
                    (if h : i < 6404 then (if h : i < 6225 then checkRangeFast_sound ch2A_vst_chk_98 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_99 (by omega) (by omega)) else (if h : i < 6530 then checkRangeFast_sound ch2A_vst_chk_100 (by omega) (by omega) else (if h : i < 6618 then checkRangeFast_sound ch2A_vst_chk_101 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_102 (by omega) (by omega))))
            else
              if h : i < 8060 then
                if h : i < 7407 then
                  (if h : i < 7032 then (if h : i < 6853 then (if h : i < 6792 then checkRangeFast_sound ch2A_vst_chk_103 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_104 (by omega) (by omega)) else (if h : i < 6905 then checkRangeFast_sound ch2A_vst_chk_105 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_106 (by omega) (by omega))) else (if h : i < 7204 then (if h : i < 7130 then checkRangeFast_sound ch2A_vst_chk_107 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_108 (by omega) (by omega)) else (if h : i < 7280 then checkRangeFast_sound ch2A_vst_chk_109 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_110 (by omega) (by omega))))
                else
                  if h : i < 7673 then
                    (if h : i < 7544 then (if h : i < 7502 then checkRangeFast_sound ch2A_vst_chk_111 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_112 (by omega) (by omega)) else (if h : i < 7605 then checkRangeFast_sound ch2A_vst_chk_113 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_114 (by omega) (by omega)))
                  else
                    (if h : i < 7806 then (if h : i < 7745 then checkRangeFast_sound ch2A_vst_chk_115 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_116 (by omega) (by omega)) else (if h : i < 7868 then checkRangeFast_sound ch2A_vst_chk_117 (by omega) (by omega) else (if h : i < 7955 then checkRangeFast_sound ch2A_vst_chk_118 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_119 (by omega) (by omega))))
              else
                if h : i < 8990 then
                  if h : i < 8498 then
                    (if h : i < 8319 then (if h : i < 8189 then checkRangeFast_sound ch2A_vst_chk_120 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_121 (by omega) (by omega)) else (if h : i < 8445 then checkRangeFast_sound ch2A_vst_chk_122 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_123 (by omega) (by omega)))
                  else
                    (if h : i < 8705 then (if h : i < 8610 then checkRangeFast_sound ch2A_vst_chk_124 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_125 (by omega) (by omega)) else (if h : i < 8768 then checkRangeFast_sound ch2A_vst_chk_126 (by omega) (by omega) else (if h : i < 8843 then checkRangeFast_sound ch2A_vst_chk_127 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_128 (by omega) (by omega))))
                else
                  if h : i < 9390 then
                    (if h : i < 9175 then (if h : i < 9098 then checkRangeFast_sound ch2A_vst_chk_129 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_130 (by omega) (by omega)) else (if h : i < 9271 then checkRangeFast_sound ch2A_vst_chk_131 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_132 (by omega) (by omega)))
                  else
                    (if h : i < 9532 then (if h : i < 9471 then checkRangeFast_sound ch2A_vst_chk_133 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_134 (by omega) (by omega)) else (if h : i < 9585 then checkRangeFast_sound ch2A_vst_chk_135 (by omega) (by omega) else (if h : i < 9669 then checkRangeFast_sound ch2A_vst_chk_136 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_137 (by omega) (by omega))))
        else
          if h : i < 16356 then
            if h : i < 13011 then
              if h : i < 11398 then
                if h : i < 10553 then
                  (if h : i < 10069 then (if h : i < 9898 then (if h : i < 9819 then checkRangeFast_sound ch2A_vst_chk_138 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_139 (by omega) (by omega)) else (if h : i < 9961 then checkRangeFast_sound ch2A_vst_chk_140 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_141 (by omega) (by omega))) else (if h : i < 10307 then (if h : i < 10140 then checkRangeFast_sound ch2A_vst_chk_142 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_143 (by omega) (by omega)) else (if h : i < 10435 then checkRangeFast_sound ch2A_vst_chk_144 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_145 (by omega) (by omega))))
                else
                  if h : i < 10876 then
                    (if h : i < 10749 then (if h : i < 10657 then checkRangeFast_sound ch2A_vst_chk_146 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_147 (by omega) (by omega)) else (if h : i < 10811 then checkRangeFast_sound ch2A_vst_chk_148 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_149 (by omega) (by omega)))
                  else
                    (if h : i < 11139 then (if h : i < 11022 then checkRangeFast_sound ch2A_vst_chk_150 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_151 (by omega) (by omega)) else (if h : i < 11218 then checkRangeFast_sound ch2A_vst_chk_152 (by omega) (by omega) else (if h : i < 11314 then checkRangeFast_sound ch2A_vst_chk_153 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_154 (by omega) (by omega))))
              else
                if h : i < 12033 then
                  (if h : i < 11726 then (if h : i < 11643 then (if h : i < 11539 then checkRangeFast_sound ch2A_vst_chk_155 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_156 (by omega) (by omega)) else (if h : i < 11677 then checkRangeFast_sound ch2A_vst_chk_157 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_158 (by omega) (by omega))) else (if h : i < 11880 then (if h : i < 11798 then checkRangeFast_sound ch2A_vst_chk_159 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_160 (by omega) (by omega)) else (if h : i < 11954 then checkRangeFast_sound ch2A_vst_chk_161 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_162 (by omega) (by omega))))
                else
                  if h : i < 12496 then
                    (if h : i < 12213 then (if h : i < 12104 then checkRangeFast_sound ch2A_vst_chk_163 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_164 (by omega) (by omega)) else (if h : i < 12299 then checkRangeFast_sound ch2A_vst_chk_165 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_166 (by omega) (by omega)))
                  else
                    (if h : i < 12720 then (if h : i < 12562 then checkRangeFast_sound ch2A_vst_chk_167 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_168 (by omega) (by omega)) else (if h : i < 12835 then checkRangeFast_sound ch2A_vst_chk_169 (by omega) (by omega) else (if h : i < 12941 then checkRangeFast_sound ch2A_vst_chk_170 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_171 (by omega) (by omega))))
            else
              if h : i < 14563 then
                if h : i < 13845 then
                  (if h : i < 13433 then (if h : i < 13200 then (if h : i < 13075 then checkRangeFast_sound ch2A_vst_chk_172 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_173 (by omega) (by omega)) else (if h : i < 13333 then checkRangeFast_sound ch2A_vst_chk_174 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_175 (by omega) (by omega))) else (if h : i < 13619 then (if h : i < 13505 then checkRangeFast_sound ch2A_vst_chk_176 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_177 (by omega) (by omega)) else (if h : i < 13745 then checkRangeFast_sound ch2A_vst_chk_178 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_179 (by omega) (by omega))))
                else
                  if h : i < 14124 then
                    (if h : i < 13978 then (if h : i < 13932 then checkRangeFast_sound ch2A_vst_chk_180 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_181 (by omega) (by omega)) else (if h : i < 14041 then checkRangeFast_sound ch2A_vst_chk_182 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_183 (by omega) (by omega)))
                  else
                    (if h : i < 14291 then (if h : i < 14203 then checkRangeFast_sound ch2A_vst_chk_184 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_185 (by omega) (by omega)) else (if h : i < 14373 then checkRangeFast_sound ch2A_vst_chk_186 (by omega) (by omega) else (if h : i < 14445 then checkRangeFast_sound ch2A_vst_chk_187 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_188 (by omega) (by omega))))
              else
                if h : i < 15604 then
                  if h : i < 15144 then
                    (if h : i < 14891 then (if h : i < 14761 then checkRangeFast_sound ch2A_vst_chk_189 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_190 (by omega) (by omega)) else (if h : i < 15037 then checkRangeFast_sound ch2A_vst_chk_191 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_192 (by omega) (by omega)))
                  else
                    (if h : i < 15310 then (if h : i < 15253 then checkRangeFast_sound ch2A_vst_chk_193 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_194 (by omega) (by omega)) else (if h : i < 15375 then checkRangeFast_sound ch2A_vst_chk_195 (by omega) (by omega) else (if h : i < 15441 then checkRangeFast_sound ch2A_vst_chk_196 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_197 (by omega) (by omega))))
                else
                  if h : i < 15977 then
                    (if h : i < 15787 then (if h : i < 15706 then checkRangeFast_sound ch2A_vst_chk_198 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_199 (by omega) (by omega)) else (if h : i < 15894 then checkRangeFast_sound ch2A_vst_chk_200 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_201 (by omega) (by omega)))
                  else
                    (if h : i < 16197 then (if h : i < 16130 then checkRangeFast_sound ch2A_vst_chk_202 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_203 (by omega) (by omega)) else (if h : i < 16283 then checkRangeFast_sound ch2A_vst_chk_204 (by omega) (by omega) else (if h : i < 16316 then checkRangeFast_sound ch2A_vst_chk_205 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_206 (by omega) (by omega))))
          else
            if h : i < 19440 then
              if h : i < 17814 then
                if h : i < 16851 then
                  (if h : i < 16569 then (if h : i < 16472 then (if h : i < 16404 then checkRangeFast_sound ch2A_vst_chk_207 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_208 (by omega) (by omega)) else (if h : i < 16509 then checkRangeFast_sound ch2A_vst_chk_209 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_210 (by omega) (by omega))) else (if h : i < 16705 then (if h : i < 16648 then checkRangeFast_sound ch2A_vst_chk_211 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_212 (by omega) (by omega)) else (if h : i < 16770 then checkRangeFast_sound ch2A_vst_chk_213 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_214 (by omega) (by omega))))
                else
                  if h : i < 17396 then
                    (if h : i < 17131 then (if h : i < 16960 then checkRangeFast_sound ch2A_vst_chk_215 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_216 (by omega) (by omega)) else (if h : i < 17291 then checkRangeFast_sound ch2A_vst_chk_217 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_218 (by omega) (by omega)))
                  else
                    (if h : i < 17590 then (if h : i < 17511 then checkRangeFast_sound ch2A_vst_chk_219 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_220 (by omega) (by omega)) else (if h : i < 17631 then checkRangeFast_sound ch2A_vst_chk_221 (by omega) (by omega) else (if h : i < 17687 then checkRangeFast_sound ch2A_vst_chk_222 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_223 (by omega) (by omega))))
              else
                if h : i < 18432 then
                  if h : i < 18144 then
                    (if h : i < 17984 then (if h : i < 17916 then checkRangeFast_sound ch2A_vst_chk_224 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_225 (by omega) (by omega)) else (if h : i < 18072 then checkRangeFast_sound ch2A_vst_chk_226 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_227 (by omega) (by omega)))
                  else
                    (if h : i < 18288 then (if h : i < 18254 then checkRangeFast_sound ch2A_vst_chk_228 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_229 (by omega) (by omega)) else (if h : i < 18342 then checkRangeFast_sound ch2A_vst_chk_230 (by omega) (by omega) else (if h : i < 18377 then checkRangeFast_sound ch2A_vst_chk_231 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_232 (by omega) (by omega))))
                else
                  if h : i < 18750 then
                    (if h : i < 18576 then (if h : i < 18514 then checkRangeFast_sound ch2A_vst_chk_233 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_234 (by omega) (by omega)) else (if h : i < 18669 then checkRangeFast_sound ch2A_vst_chk_235 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_236 (by omega) (by omega)))
                  else
                    (if h : i < 18968 then (if h : i < 18837 then checkRangeFast_sound ch2A_vst_chk_237 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_238 (by omega) (by omega)) else (if h : i < 19197 then checkRangeFast_sound ch2A_vst_chk_239 (by omega) (by omega) else (if h : i < 19343 then checkRangeFast_sound ch2A_vst_chk_240 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_241 (by omega) (by omega))))
            else
              if h : i < 20787 then
                if h : i < 20167 then
                  (if h : i < 19738 then (if h : i < 19610 then (if h : i < 19547 then checkRangeFast_sound ch2A_vst_chk_242 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_243 (by omega) (by omega)) else (if h : i < 19675 then checkRangeFast_sound ch2A_vst_chk_244 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_245 (by omega) (by omega))) else (if h : i < 19985 then (if h : i < 19876 then checkRangeFast_sound ch2A_vst_chk_246 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_247 (by omega) (by omega)) else (if h : i < 20066 then checkRangeFast_sound ch2A_vst_chk_248 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_249 (by omega) (by omega))))
                else
                  if h : i < 20497 then
                    (if h : i < 20382 then (if h : i < 20278 then checkRangeFast_sound ch2A_vst_chk_250 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_251 (by omega) (by omega)) else (if h : i < 20454 then checkRangeFast_sound ch2A_vst_chk_252 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_253 (by omega) (by omega)))
                  else
                    (if h : i < 20586 then (if h : i < 20533 then checkRangeFast_sound ch2A_vst_chk_254 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_255 (by omega) (by omega)) else (if h : i < 20635 then checkRangeFast_sound ch2A_vst_chk_256 (by omega) (by omega) else (if h : i < 20708 then checkRangeFast_sound ch2A_vst_chk_257 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_258 (by omega) (by omega))))
              else
                if h : i < 21677 then
                  if h : i < 21216 then
                    (if h : i < 20950 then (if h : i < 20859 then checkRangeFast_sound ch2A_vst_chk_259 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_260 (by omega) (by omega)) else (if h : i < 21065 then checkRangeFast_sound ch2A_vst_chk_261 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_262 (by omega) (by omega)))
                  else
                    (if h : i < 21438 then (if h : i < 21341 then checkRangeFast_sound ch2A_vst_chk_263 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_264 (by omega) (by omega)) else (if h : i < 21530 then checkRangeFast_sound ch2A_vst_chk_265 (by omega) (by omega) else (if h : i < 21597 then checkRangeFast_sound ch2A_vst_chk_266 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_267 (by omega) (by omega))))
                else
                  if h : i < 22031 then
                    (if h : i < 21880 then (if h : i < 21792 then checkRangeFast_sound ch2A_vst_chk_268 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_269 (by omega) (by omega)) else (if h : i < 21958 then checkRangeFast_sound ch2A_vst_chk_270 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_271 (by omega) (by omega)))
                  else
                    (if h : i < 22192 then (if h : i < 22119 then checkRangeFast_sound ch2A_vst_chk_272 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_273 (by omega) (by omega)) else (if h : i < 22234 then checkRangeFast_sound ch2A_vst_chk_274 (by omega) (by omega) else (if h : i < 22294 then checkRangeFast_sound ch2A_vst_chk_275 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_276 (by omega) (by omega))))
      else
        if h : i < 37570 then
          if h : i < 29860 then
            if h : i < 26350 then
              if h : i < 24215 then
                if h : i < 23293 then
                  (if h : i < 22729 then (if h : i < 22539 then (if h : i < 22450 then checkRangeFast_sound ch2A_vst_chk_277 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_278 (by omega) (by omega)) else (if h : i < 22607 then checkRangeFast_sound ch2A_vst_chk_279 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_280 (by omega) (by omega))) else (if h : i < 23054 then (if h : i < 22877 then checkRangeFast_sound ch2A_vst_chk_281 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_282 (by omega) (by omega)) else (if h : i < 23188 then checkRangeFast_sound ch2A_vst_chk_283 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_284 (by omega) (by omega))))
                else
                  if h : i < 23701 then
                    (if h : i < 23444 then (if h : i < 23363 then checkRangeFast_sound ch2A_vst_chk_285 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_286 (by omega) (by omega)) else (if h : i < 23601 then checkRangeFast_sound ch2A_vst_chk_287 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_288 (by omega) (by omega)))
                  else
                    (if h : i < 23958 then (if h : i < 23815 then checkRangeFast_sound ch2A_vst_chk_289 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_290 (by omega) (by omega)) else (if h : i < 24054 then checkRangeFast_sound ch2A_vst_chk_291 (by omega) (by omega) else (if h : i < 24132 then checkRangeFast_sound ch2A_vst_chk_292 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_293 (by omega) (by omega))))
              else
                if h : i < 25237 then
                  (if h : i < 24794 then (if h : i < 24434 then (if h : i < 24322 then checkRangeFast_sound ch2A_vst_chk_294 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_295 (by omega) (by omega)) else (if h : i < 24639 then checkRangeFast_sound ch2A_vst_chk_296 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_297 (by omega) (by omega))) else (if h : i < 25004 then (if h : i < 24914 then checkRangeFast_sound ch2A_vst_chk_298 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_299 (by omega) (by omega)) else (if h : i < 25156 then checkRangeFast_sound ch2A_vst_chk_300 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_301 (by omega) (by omega))))
                else
                  if h : i < 25666 then
                    (if h : i < 25504 then (if h : i < 25351 then checkRangeFast_sound ch2A_vst_chk_302 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_303 (by omega) (by omega)) else (if h : i < 25574 then checkRangeFast_sound ch2A_vst_chk_304 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_305 (by omega) (by omega)))
                  else
                    (if h : i < 25929 then (if h : i < 25775 then checkRangeFast_sound ch2A_vst_chk_306 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_307 (by omega) (by omega)) else (if h : i < 26127 then checkRangeFast_sound ch2A_vst_chk_308 (by omega) (by omega) else (if h : i < 26259 then checkRangeFast_sound ch2A_vst_chk_309 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_310 (by omega) (by omega))))
            else
              if h : i < 27992 then
                if h : i < 27081 then
                  (if h : i < 26837 then (if h : i < 26618 then (if h : i < 26523 then checkRangeFast_sound ch2A_vst_chk_311 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_312 (by omega) (by omega)) else (if h : i < 26746 then checkRangeFast_sound ch2A_vst_chk_313 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_314 (by omega) (by omega))) else (if h : i < 26935 then (if h : i < 26885 then checkRangeFast_sound ch2A_vst_chk_315 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_316 (by omega) (by omega)) else (if h : i < 26995 then checkRangeFast_sound ch2A_vst_chk_317 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_318 (by omega) (by omega))))
                else
                  if h : i < 27531 then
                    (if h : i < 27283 then (if h : i < 27163 then checkRangeFast_sound ch2A_vst_chk_319 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_320 (by omega) (by omega)) else (if h : i < 27410 then checkRangeFast_sound ch2A_vst_chk_321 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_322 (by omega) (by omega)))
                  else
                    (if h : i < 27666 then (if h : i < 27601 then checkRangeFast_sound ch2A_vst_chk_323 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_324 (by omega) (by omega)) else (if h : i < 27800 then checkRangeFast_sound ch2A_vst_chk_325 (by omega) (by omega) else (if h : i < 27881 then checkRangeFast_sound ch2A_vst_chk_326 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_327 (by omega) (by omega))))
              else
                if h : i < 28919 then
                  if h : i < 28285 then
                    (if h : i < 28135 then (if h : i < 28065 then checkRangeFast_sound ch2A_vst_chk_328 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_329 (by omega) (by omega)) else (if h : i < 28196 then checkRangeFast_sound ch2A_vst_chk_330 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_331 (by omega) (by omega)))
                  else
                    (if h : i < 28587 then (if h : i < 28407 then checkRangeFast_sound ch2A_vst_chk_332 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_333 (by omega) (by omega)) else (if h : i < 28720 then checkRangeFast_sound ch2A_vst_chk_334 (by omega) (by omega) else (if h : i < 28822 then checkRangeFast_sound ch2A_vst_chk_335 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_336 (by omega) (by omega))))
                else
                  if h : i < 29328 then
                    (if h : i < 29134 then (if h : i < 29039 then checkRangeFast_sound ch2A_vst_chk_337 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_338 (by omega) (by omega)) else (if h : i < 29257 then checkRangeFast_sound ch2A_vst_chk_339 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_340 (by omega) (by omega)))
                  else
                    (if h : i < 29491 then (if h : i < 29395 then checkRangeFast_sound ch2A_vst_chk_341 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_342 (by omega) (by omega)) else (if h : i < 29576 then checkRangeFast_sound ch2A_vst_chk_343 (by omega) (by omega) else (if h : i < 29691 then checkRangeFast_sound ch2A_vst_chk_344 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_345 (by omega) (by omega))))
          else
            if h : i < 33618 then
              if h : i < 31714 then
                if h : i < 30665 then
                  (if h : i < 30301 then (if h : i < 30068 then (if h : i < 29985 then checkRangeFast_sound ch2A_vst_chk_346 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_347 (by omega) (by omega)) else (if h : i < 30207 then checkRangeFast_sound ch2A_vst_chk_348 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_349 (by omega) (by omega))) else (if h : i < 30518 then (if h : i < 30402 then checkRangeFast_sound ch2A_vst_chk_350 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_351 (by omega) (by omega)) else (if h : i < 30593 then checkRangeFast_sound ch2A_vst_chk_352 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_353 (by omega) (by omega))))
                else
                  if h : i < 31148 then
                    (if h : i < 30839 then (if h : i < 30752 then checkRangeFast_sound ch2A_vst_chk_354 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_355 (by omega) (by omega)) else (if h : i < 30960 then checkRangeFast_sound ch2A_vst_chk_356 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_357 (by omega) (by omega)))
                  else
                    (if h : i < 31376 then (if h : i < 31276 then checkRangeFast_sound ch2A_vst_chk_358 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_359 (by omega) (by omega)) else (if h : i < 31496 then checkRangeFast_sound ch2A_vst_chk_360 (by omega) (by omega) else (if h : i < 31604 then checkRangeFast_sound ch2A_vst_chk_361 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_362 (by omega) (by omega))))
              else
                if h : i < 32708 then
                  if h : i < 32087 then
                    (if h : i < 31914 then (if h : i < 31845 then checkRangeFast_sound ch2A_vst_chk_363 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_364 (by omega) (by omega)) else (if h : i < 31990 then checkRangeFast_sound ch2A_vst_chk_365 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_366 (by omega) (by omega)))
                  else
                    (if h : i < 32284 then (if h : i < 32165 then checkRangeFast_sound ch2A_vst_chk_367 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_368 (by omega) (by omega)) else (if h : i < 32481 then checkRangeFast_sound ch2A_vst_chk_369 (by omega) (by omega) else (if h : i < 32615 then checkRangeFast_sound ch2A_vst_chk_370 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_371 (by omega) (by omega))))
                else
                  if h : i < 33159 then
                    (if h : i < 32940 then (if h : i < 32834 then checkRangeFast_sound ch2A_vst_chk_372 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_373 (by omega) (by omega)) else (if h : i < 33048 then checkRangeFast_sound ch2A_vst_chk_374 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_375 (by omega) (by omega)))
                  else
                    (if h : i < 33314 then (if h : i < 33243 then checkRangeFast_sound ch2A_vst_chk_376 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_377 (by omega) (by omega)) else (if h : i < 33406 then checkRangeFast_sound ch2A_vst_chk_378 (by omega) (by omega) else (if h : i < 33491 then checkRangeFast_sound ch2A_vst_chk_379 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_380 (by omega) (by omega))))
            else
              if h : i < 35696 then
                if h : i < 34610 then
                  (if h : i < 34214 then (if h : i < 33981 then (if h : i < 33842 then checkRangeFast_sound ch2A_vst_chk_381 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_382 (by omega) (by omega)) else (if h : i < 34074 then checkRangeFast_sound ch2A_vst_chk_383 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_384 (by omega) (by omega))) else (if h : i < 34419 then (if h : i < 34306 then checkRangeFast_sound ch2A_vst_chk_385 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_386 (by omega) (by omega)) else (if h : i < 34536 then checkRangeFast_sound ch2A_vst_chk_387 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_388 (by omega) (by omega))))
                else
                  if h : i < 35081 then
                    (if h : i < 34787 then (if h : i < 34692 then checkRangeFast_sound ch2A_vst_chk_389 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_390 (by omega) (by omega)) else (if h : i < 34882 then checkRangeFast_sound ch2A_vst_chk_391 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_392 (by omega) (by omega)))
                  else
                    (if h : i < 35368 then (if h : i < 35261 then checkRangeFast_sound ch2A_vst_chk_393 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_394 (by omega) (by omega)) else (if h : i < 35478 then checkRangeFast_sound ch2A_vst_chk_395 (by omega) (by omega) else (if h : i < 35591 then checkRangeFast_sound ch2A_vst_chk_396 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_397 (by omega) (by omega))))
              else
                if h : i < 36631 then
                  if h : i < 36039 then
                    (if h : i < 35885 then (if h : i < 35830 then checkRangeFast_sound ch2A_vst_chk_398 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_399 (by omega) (by omega)) else (if h : i < 35948 then checkRangeFast_sound ch2A_vst_chk_400 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_401 (by omega) (by omega)))
                  else
                    (if h : i < 36232 then (if h : i < 36102 then checkRangeFast_sound ch2A_vst_chk_402 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_403 (by omega) (by omega)) else (if h : i < 36443 then checkRangeFast_sound ch2A_vst_chk_404 (by omega) (by omega) else (if h : i < 36578 then checkRangeFast_sound ch2A_vst_chk_405 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_406 (by omega) (by omega))))
                else
                  if h : i < 37058 then
                    (if h : i < 36869 then (if h : i < 36764 then checkRangeFast_sound ch2A_vst_chk_407 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_408 (by omega) (by omega)) else (if h : i < 37004 then checkRangeFast_sound ch2A_vst_chk_409 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_410 (by omega) (by omega)))
                  else
                    (if h : i < 37213 then (if h : i < 37130 then checkRangeFast_sound ch2A_vst_chk_411 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_412 (by omega) (by omega)) else (if h : i < 37282 then checkRangeFast_sound ch2A_vst_chk_413 (by omega) (by omega) else (if h : i < 37408 then checkRangeFast_sound ch2A_vst_chk_414 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_415 (by omega) (by omega))))
        else
          if h : i < 44833 then
            if h : i < 41201 then
              if h : i < 39192 then
                if h : i < 38310 then
                  (if h : i < 37996 then (if h : i < 37790 then (if h : i < 37697 then checkRangeFast_sound ch2A_vst_chk_416 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_417 (by omega) (by omega)) else (if h : i < 37895 then checkRangeFast_sound ch2A_vst_chk_418 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_419 (by omega) (by omega))) else (if h : i < 38159 then (if h : i < 38102 then checkRangeFast_sound ch2A_vst_chk_420 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_421 (by omega) (by omega)) else (if h : i < 38221 then checkRangeFast_sound ch2A_vst_chk_422 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_423 (by omega) (by omega))))
                else
                  if h : i < 38762 then
                    (if h : i < 38533 then (if h : i < 38402 then checkRangeFast_sound ch2A_vst_chk_424 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_425 (by omega) (by omega)) else (if h : i < 38653 then checkRangeFast_sound ch2A_vst_chk_426 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_427 (by omega) (by omega)))
                  else
                    (if h : i < 38975 then (if h : i < 38872 then checkRangeFast_sound ch2A_vst_chk_428 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_429 (by omega) (by omega)) else (if h : i < 39056 then checkRangeFast_sound ch2A_vst_chk_430 (by omega) (by omega) else (if h : i < 39121 then checkRangeFast_sound ch2A_vst_chk_431 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_432 (by omega) (by omega))))
              else
                if h : i < 40049 then
                  (if h : i < 39690 then (if h : i < 39463 then (if h : i < 39337 then checkRangeFast_sound ch2A_vst_chk_433 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_434 (by omega) (by omega)) else (if h : i < 39585 then checkRangeFast_sound ch2A_vst_chk_435 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_436 (by omega) (by omega))) else (if h : i < 39864 then (if h : i < 39769 then checkRangeFast_sound ch2A_vst_chk_437 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_438 (by omega) (by omega)) else (if h : i < 39944 then checkRangeFast_sound ch2A_vst_chk_439 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_440 (by omega) (by omega))))
                else
                  if h : i < 40552 then
                    (if h : i < 40267 then (if h : i < 40157 then checkRangeFast_sound ch2A_vst_chk_441 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_442 (by omega) (by omega)) else (if h : i < 40410 then checkRangeFast_sound ch2A_vst_chk_443 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_444 (by omega) (by omega)))
                  else
                    (if h : i < 40827 then (if h : i < 40687 then checkRangeFast_sound ch2A_vst_chk_445 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_446 (by omega) (by omega)) else (if h : i < 40985 then checkRangeFast_sound ch2A_vst_chk_447 (by omega) (by omega) else (if h : i < 41106 then checkRangeFast_sound ch2A_vst_chk_448 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_449 (by omega) (by omega))))
            else
              if h : i < 42941 then
                if h : i < 42011 then
                  (if h : i < 41631 then (if h : i < 41400 then (if h : i < 41317 then checkRangeFast_sound ch2A_vst_chk_450 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_451 (by omega) (by omega)) else (if h : i < 41537 then checkRangeFast_sound ch2A_vst_chk_452 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_453 (by omega) (by omega))) else (if h : i < 41784 then (if h : i < 41686 then checkRangeFast_sound ch2A_vst_chk_454 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_455 (by omega) (by omega)) else (if h : i < 41926 then checkRangeFast_sound ch2A_vst_chk_456 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_457 (by omega) (by omega))))
                else
                  if h : i < 42358 then
                    (if h : i < 42171 then (if h : i < 42097 then checkRangeFast_sound ch2A_vst_chk_458 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_459 (by omega) (by omega)) else (if h : i < 42257 then checkRangeFast_sound ch2A_vst_chk_460 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_461 (by omega) (by omega)))
                  else
                    (if h : i < 42623 then (if h : i < 42540 then checkRangeFast_sound ch2A_vst_chk_462 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_463 (by omega) (by omega)) else (if h : i < 42749 then checkRangeFast_sound ch2A_vst_chk_464 (by omega) (by omega) else (if h : i < 42865 then checkRangeFast_sound ch2A_vst_chk_465 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_466 (by omega) (by omega))))
              else
                if h : i < 43986 then
                  if h : i < 43387 then
                    (if h : i < 43100 then (if h : i < 43003 then checkRangeFast_sound ch2A_vst_chk_467 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_468 (by omega) (by omega)) else (if h : i < 43186 then checkRangeFast_sound ch2A_vst_chk_469 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_470 (by omega) (by omega)))
                  else
                    (if h : i < 43662 then (if h : i < 43531 then checkRangeFast_sound ch2A_vst_chk_471 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_472 (by omega) (by omega)) else (if h : i < 43770 then checkRangeFast_sound ch2A_vst_chk_473 (by omega) (by omega) else (if h : i < 43875 then checkRangeFast_sound ch2A_vst_chk_474 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_475 (by omega) (by omega))))
                else
                  if h : i < 44261 then
                    (if h : i < 44104 then (if h : i < 44072 then checkRangeFast_sound ch2A_vst_chk_476 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_477 (by omega) (by omega)) else (if h : i < 44179 then checkRangeFast_sound ch2A_vst_chk_478 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_479 (by omega) (by omega)))
                  else
                    (if h : i < 44429 then (if h : i < 44340 then checkRangeFast_sound ch2A_vst_chk_480 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_481 (by omega) (by omega)) else (if h : i < 44614 then checkRangeFast_sound ch2A_vst_chk_482 (by omega) (by omega) else (if h : i < 44723 then checkRangeFast_sound ch2A_vst_chk_483 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_484 (by omega) (by omega))))
          else
            if h : i < 48665 then
              if h : i < 46705 then
                if h : i < 45592 then
                  (if h : i < 45262 then (if h : i < 45063 then (if h : i < 44912 then checkRangeFast_sound ch2A_vst_chk_485 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_486 (by omega) (by omega)) else (if h : i < 45155 then checkRangeFast_sound ch2A_vst_chk_487 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_488 (by omega) (by omega))) else (if h : i < 45422 then (if h : i < 45344 then checkRangeFast_sound ch2A_vst_chk_489 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_490 (by omega) (by omega)) else (if h : i < 45495 then checkRangeFast_sound ch2A_vst_chk_491 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_492 (by omega) (by omega))))
                else
                  if h : i < 46151 then
                    (if h : i < 45890 then (if h : i < 45692 then checkRangeFast_sound ch2A_vst_chk_493 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_494 (by omega) (by omega)) else (if h : i < 46049 then checkRangeFast_sound ch2A_vst_chk_495 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_496 (by omega) (by omega)))
                  else
                    (if h : i < 46341 then (if h : i < 46231 then checkRangeFast_sound ch2A_vst_chk_497 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_498 (by omega) (by omega)) else (if h : i < 46475 then checkRangeFast_sound ch2A_vst_chk_499 (by omega) (by omega) else (if h : i < 46576 then checkRangeFast_sound ch2A_vst_chk_500 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_501 (by omega) (by omega))))
              else
                if h : i < 47733 then
                  if h : i < 47067 then
                    (if h : i < 46878 then (if h : i < 46797 then checkRangeFast_sound ch2A_vst_chk_502 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_503 (by omega) (by omega)) else (if h : i < 46970 then checkRangeFast_sound ch2A_vst_chk_504 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_505 (by omega) (by omega)))
                  else
                    (if h : i < 47388 then (if h : i < 47200 then checkRangeFast_sound ch2A_vst_chk_506 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_507 (by omega) (by omega)) else (if h : i < 47524 then checkRangeFast_sound ch2A_vst_chk_508 (by omega) (by omega) else (if h : i < 47617 then checkRangeFast_sound ch2A_vst_chk_509 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_510 (by omega) (by omega))))
                else
                  if h : i < 48199 then
                    (if h : i < 47958 then (if h : i < 47872 then checkRangeFast_sound ch2A_vst_chk_511 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_512 (by omega) (by omega)) else (if h : i < 48077 then checkRangeFast_sound ch2A_vst_chk_513 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_514 (by omega) (by omega)))
                  else
                    (if h : i < 48362 then (if h : i < 48274 then checkRangeFast_sound ch2A_vst_chk_515 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_516 (by omega) (by omega)) else (if h : i < 48460 then checkRangeFast_sound ch2A_vst_chk_517 (by omega) (by omega) else (if h : i < 48554 then checkRangeFast_sound ch2A_vst_chk_518 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_519 (by omega) (by omega))))
            else
              if h : i < 50780 then
                if h : i < 49773 then
                  (if h : i < 49260 then (if h : i < 49050 then (if h : i < 48881 then checkRangeFast_sound ch2A_vst_chk_520 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_521 (by omega) (by omega)) else (if h : i < 49147 then checkRangeFast_sound ch2A_vst_chk_522 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_523 (by omega) (by omega))) else (if h : i < 49505 then (if h : i < 49409 then checkRangeFast_sound ch2A_vst_chk_524 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_525 (by omega) (by omega)) else (if h : i < 49638 then checkRangeFast_sound ch2A_vst_chk_526 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_527 (by omega) (by omega))))
                else
                  if h : i < 50109 then
                    (if h : i < 49929 then (if h : i < 49849 then checkRangeFast_sound ch2A_vst_chk_528 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_529 (by omega) (by omega)) else (if h : i < 50022 then checkRangeFast_sound ch2A_vst_chk_530 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_531 (by omega) (by omega)))
                  else
                    (if h : i < 50420 then (if h : i < 50218 then checkRangeFast_sound ch2A_vst_chk_532 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_533 (by omega) (by omega)) else (if h : i < 50582 then checkRangeFast_sound ch2A_vst_chk_534 (by omega) (by omega) else (if h : i < 50661 then checkRangeFast_sound ch2A_vst_chk_535 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_536 (by omega) (by omega))))
              else
                if h : i < 51823 then
                  if h : i < 51211 then
                    (if h : i < 51005 then (if h : i < 50895 then checkRangeFast_sound ch2A_vst_chk_537 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_538 (by omega) (by omega)) else (if h : i < 51130 then checkRangeFast_sound ch2A_vst_chk_539 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_540 (by omega) (by omega)))
                  else
                    (if h : i < 51396 then (if h : i < 51295 then checkRangeFast_sound ch2A_vst_chk_541 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_542 (by omega) (by omega)) else (if h : i < 51487 then checkRangeFast_sound ch2A_vst_chk_543 (by omega) (by omega) else (if h : i < 51601 then checkRangeFast_sound ch2A_vst_chk_544 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_545 (by omega) (by omega))))
                else
                  if h : i < 52335 then
                    (if h : i < 52089 then (if h : i < 51992 then checkRangeFast_sound ch2A_vst_chk_546 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_547 (by omega) (by omega)) else (if h : i < 52220 then checkRangeFast_sound ch2A_vst_chk_548 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_549 (by omega) (by omega)))
                  else
                    (if h : i < 52576 then (if h : i < 52443 then checkRangeFast_sound ch2A_vst_chk_550 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_551 (by omega) (by omega)) else (if h : i < 52655 then checkRangeFast_sound ch2A_vst_chk_552 (by omega) (by omega) else (if h : i < 52733 then checkRangeFast_sound ch2A_vst_chk_553 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_554 (by omega) (by omega))))

private theorem ch2A_vst_all_1 : ∀ i, 52827 ≤ i → i < 110563 → (checkVStepAt ch2A_Ns ch2A_Nrcp ch2A_vecs ch2A_stepTbl ch2A_vStep) i = true := fun i hlo hi =>
      if h : i < 81302 then
        if h : i < 69294 then
          if h : i < 61673 then
            if h : i < 57274 then
              if h : i < 55026 then
                if h : i < 53854 then
                  (if h : i < 53408 then (if h : i < 53127 then (if h : i < 52919 then checkRangeFast_sound ch2A_vst_chk_555 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_556 (by omega) (by omega)) else (if h : i < 53301 then checkRangeFast_sound ch2A_vst_chk_557 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_558 (by omega) (by omega))) else (if h : i < 53641 then (if h : i < 53539 then checkRangeFast_sound ch2A_vst_chk_559 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_560 (by omega) (by omega)) else (if h : i < 53757 then checkRangeFast_sound ch2A_vst_chk_561 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_562 (by omega) (by omega))))
                else
                  if h : i < 54288 then
                    (if h : i < 54057 then (if h : i < 53945 then checkRangeFast_sound ch2A_vst_chk_563 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_564 (by omega) (by omega)) else (if h : i < 54157 then checkRangeFast_sound ch2A_vst_chk_565 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_566 (by omega) (by omega)))
                  else
                    (if h : i < 54672 then (if h : i < 54541 then checkRangeFast_sound ch2A_vst_chk_567 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_568 (by omega) (by omega)) else (if h : i < 54759 then checkRangeFast_sound ch2A_vst_chk_569 (by omega) (by omega) else (if h : i < 54928 then checkRangeFast_sound ch2A_vst_chk_570 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_571 (by omega) (by omega))))
              else
                if h : i < 56052 then
                  (if h : i < 55443 then (if h : i < 55268 then (if h : i < 55155 then checkRangeFast_sound ch2A_vst_chk_572 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_573 (by omega) (by omega)) else (if h : i < 55348 then checkRangeFast_sound ch2A_vst_chk_574 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_575 (by omega) (by omega))) else (if h : i < 55736 then (if h : i < 55550 then checkRangeFast_sound ch2A_vst_chk_576 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_577 (by omega) (by omega)) else (if h : i < 55940 then checkRangeFast_sound ch2A_vst_chk_578 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_579 (by omega) (by omega))))
                else
                  if h : i < 56566 then
                    (if h : i < 56315 then (if h : i < 56201 then checkRangeFast_sound ch2A_vst_chk_580 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_581 (by omega) (by omega)) else (if h : i < 56463 then checkRangeFast_sound ch2A_vst_chk_582 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_583 (by omega) (by omega)))
                  else
                    (if h : i < 56771 then (if h : i < 56662 then checkRangeFast_sound ch2A_vst_chk_584 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_585 (by omega) (by omega)) else (if h : i < 56916 then checkRangeFast_sound ch2A_vst_chk_586 (by omega) (by omega) else (if h : i < 57144 then checkRangeFast_sound ch2A_vst_chk_587 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_588 (by omega) (by omega))))
            else
              if h : i < 59417 then
                if h : i < 58295 then
                  (if h : i < 57752 then (if h : i < 57539 then (if h : i < 57429 then checkRangeFast_sound ch2A_vst_chk_589 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_590 (by omega) (by omega)) else (if h : i < 57663 then checkRangeFast_sound ch2A_vst_chk_591 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_592 (by omega) (by omega))) else (if h : i < 57945 then (if h : i < 57848 then checkRangeFast_sound ch2A_vst_chk_593 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_594 (by omega) (by omega)) else (if h : i < 58129 then checkRangeFast_sound ch2A_vst_chk_595 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_596 (by omega) (by omega))))
                else
                  if h : i < 58777 then
                    (if h : i < 58542 then (if h : i < 58422 then checkRangeFast_sound ch2A_vst_chk_597 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_598 (by omega) (by omega)) else (if h : i < 58685 then checkRangeFast_sound ch2A_vst_chk_599 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_600 (by omega) (by omega)))
                  else
                    (if h : i < 58963 then (if h : i < 58865 then checkRangeFast_sound ch2A_vst_chk_601 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_602 (by omega) (by omega)) else (if h : i < 59136 then checkRangeFast_sound ch2A_vst_chk_603 (by omega) (by omega) else (if h : i < 59321 then checkRangeFast_sound ch2A_vst_chk_604 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_605 (by omega) (by omega))))
              else
                if h : i < 60527 then
                  if h : i < 59866 then
                    (if h : i < 59685 then (if h : i < 59555 then checkRangeFast_sound ch2A_vst_chk_606 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_607 (by omega) (by omega)) else (if h : i < 59780 then checkRangeFast_sound ch2A_vst_chk_608 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_609 (by omega) (by omega)))
                  else
                    (if h : i < 60107 then (if h : i < 59956 then checkRangeFast_sound ch2A_vst_chk_610 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_611 (by omega) (by omega)) else (if h : i < 60304 then checkRangeFast_sound ch2A_vst_chk_612 (by omega) (by omega) else (if h : i < 60421 then checkRangeFast_sound ch2A_vst_chk_613 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_614 (by omega) (by omega))))
                else
                  if h : i < 60949 then
                    (if h : i < 60751 then (if h : i < 60661 then checkRangeFast_sound ch2A_vst_chk_615 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_616 (by omega) (by omega)) else (if h : i < 60848 then checkRangeFast_sound ch2A_vst_chk_617 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_618 (by omega) (by omega)))
                  else
                    (if h : i < 61299 then (if h : i < 61190 then checkRangeFast_sound ch2A_vst_chk_619 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_620 (by omega) (by omega)) else (if h : i < 61441 then checkRangeFast_sound ch2A_vst_chk_621 (by omega) (by omega) else (if h : i < 61550 then checkRangeFast_sound ch2A_vst_chk_622 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_623 (by omega) (by omega))))
          else
            if h : i < 65636 then
              if h : i < 63701 then
                if h : i < 62628 then
                  (if h : i < 62187 then (if h : i < 61859 then (if h : i < 61759 then checkRangeFast_sound ch2A_vst_chk_624 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_625 (by omega) (by omega)) else (if h : i < 61979 then checkRangeFast_sound ch2A_vst_chk_626 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_627 (by omega) (by omega))) else (if h : i < 62424 then (if h : i < 62293 then checkRangeFast_sound ch2A_vst_chk_628 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_629 (by omega) (by omega)) else (if h : i < 62514 then checkRangeFast_sound ch2A_vst_chk_630 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_631 (by omega) (by omega))))
                else
                  if h : i < 63109 then
                    (if h : i < 62811 then (if h : i < 62712 then checkRangeFast_sound ch2A_vst_chk_632 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_633 (by omega) (by omega)) else (if h : i < 62905 then checkRangeFast_sound ch2A_vst_chk_634 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_635 (by omega) (by omega)))
                  else
                    (if h : i < 63375 then (if h : i < 63258 then checkRangeFast_sound ch2A_vst_chk_636 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_637 (by omega) (by omega)) else (if h : i < 63491 then checkRangeFast_sound ch2A_vst_chk_638 (by omega) (by omega) else (if h : i < 63625 then checkRangeFast_sound ch2A_vst_chk_639 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_640 (by omega) (by omega))))
              else
                if h : i < 64684 then
                  (if h : i < 64238 then (if h : i < 63901 then (if h : i < 63800 then checkRangeFast_sound ch2A_vst_chk_641 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_642 (by omega) (by omega)) else (if h : i < 64113 then checkRangeFast_sound ch2A_vst_chk_643 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_644 (by omega) (by omega))) else (if h : i < 64485 then (if h : i < 64383 then checkRangeFast_sound ch2A_vst_chk_645 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_646 (by omega) (by omega)) else (if h : i < 64607 then checkRangeFast_sound ch2A_vst_chk_647 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_648 (by omega) (by omega))))
                else
                  if h : i < 65144 then
                    (if h : i < 64832 then (if h : i < 64784 then checkRangeFast_sound ch2A_vst_chk_649 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_650 (by omega) (by omega)) else (if h : i < 64946 then checkRangeFast_sound ch2A_vst_chk_651 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_652 (by omega) (by omega)))
                  else
                    (if h : i < 65379 then (if h : i < 65251 then checkRangeFast_sound ch2A_vst_chk_653 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_654 (by omega) (by omega)) else (if h : i < 65489 then checkRangeFast_sound ch2A_vst_chk_655 (by omega) (by omega) else (if h : i < 65563 then checkRangeFast_sound ch2A_vst_chk_656 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_657 (by omega) (by omega))))
            else
              if h : i < 67592 then
                if h : i < 66526 then
                  (if h : i < 66130 then (if h : i < 65850 then (if h : i < 65730 then checkRangeFast_sound ch2A_vst_chk_658 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_659 (by omega) (by omega)) else (if h : i < 66051 then checkRangeFast_sound ch2A_vst_chk_660 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_661 (by omega) (by omega))) else (if h : i < 66343 then (if h : i < 66248 then checkRangeFast_sound ch2A_vst_chk_662 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_663 (by omega) (by omega)) else (if h : i < 66458 then checkRangeFast_sound ch2A_vst_chk_664 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_665 (by omega) (by omega))))
                else
                  if h : i < 66998 then
                    (if h : i < 66698 then (if h : i < 66602 then checkRangeFast_sound ch2A_vst_chk_666 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_667 (by omega) (by omega)) else (if h : i < 66890 then checkRangeFast_sound ch2A_vst_chk_668 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_669 (by omega) (by omega)))
                  else
                    (if h : i < 67200 then (if h : i < 67115 then checkRangeFast_sound ch2A_vst_chk_670 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_671 (by omega) (by omega)) else (if h : i < 67292 then checkRangeFast_sound ch2A_vst_chk_672 (by omega) (by omega) else (if h : i < 67453 then checkRangeFast_sound ch2A_vst_chk_673 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_674 (by omega) (by omega))))
              else
                if h : i < 68659 then
                  if h : i < 68105 then
                    (if h : i < 67819 then (if h : i < 67720 then checkRangeFast_sound ch2A_vst_chk_675 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_676 (by omega) (by omega)) else (if h : i < 67959 then checkRangeFast_sound ch2A_vst_chk_677 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_678 (by omega) (by omega)))
                  else
                    (if h : i < 68393 then (if h : i < 68243 then checkRangeFast_sound ch2A_vst_chk_679 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_680 (by omega) (by omega)) else (if h : i < 68561 then checkRangeFast_sound ch2A_vst_chk_681 (by omega) (by omega) else (if h : i < 68593 then checkRangeFast_sound ch2A_vst_chk_682 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_683 (by omega) (by omega))))
                else
                  if h : i < 68954 then
                    (if h : i < 68786 then (if h : i < 68733 then checkRangeFast_sound ch2A_vst_chk_684 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_685 (by omega) (by omega)) else (if h : i < 68873 then checkRangeFast_sound ch2A_vst_chk_686 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_687 (by omega) (by omega)))
                  else
                    (if h : i < 69054 then (if h : i < 69010 then checkRangeFast_sound ch2A_vst_chk_688 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_689 (by omega) (by omega)) else (if h : i < 69117 then checkRangeFast_sound ch2A_vst_chk_690 (by omega) (by omega) else (if h : i < 69233 then checkRangeFast_sound ch2A_vst_chk_691 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_692 (by omega) (by omega))))
        else
          if h : i < 74535 then
            if h : i < 71709 then
              if h : i < 70524 then
                if h : i < 69883 then
                  (if h : i < 69558 then (if h : i < 69438 then (if h : i < 69373 then checkRangeFast_sound ch2A_vst_chk_693 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_694 (by omega) (by omega)) else (if h : i < 69493 then checkRangeFast_sound ch2A_vst_chk_695 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_696 (by omega) (by omega))) else (if h : i < 69755 then (if h : i < 69644 then checkRangeFast_sound ch2A_vst_chk_697 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_698 (by omega) (by omega)) else (if h : i < 69825 then checkRangeFast_sound ch2A_vst_chk_699 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_700 (by omega) (by omega))))
                else
                  if h : i < 70159 then
                    (if h : i < 70028 then (if h : i < 69976 then checkRangeFast_sound ch2A_vst_chk_701 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_702 (by omega) (by omega)) else (if h : i < 70106 then checkRangeFast_sound ch2A_vst_chk_703 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_704 (by omega) (by omega)))
                  else
                    (if h : i < 70256 then (if h : i < 70223 then checkRangeFast_sound ch2A_vst_chk_705 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_706 (by omega) (by omega)) else (if h : i < 70323 then checkRangeFast_sound ch2A_vst_chk_707 (by omega) (by omega) else (if h : i < 70391 then checkRangeFast_sound ch2A_vst_chk_708 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_709 (by omega) (by omega))))
              else
                if h : i < 71060 then
                  (if h : i < 70790 then (if h : i < 70661 then (if h : i < 70603 then checkRangeFast_sound ch2A_vst_chk_710 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_711 (by omega) (by omega)) else (if h : i < 70706 then checkRangeFast_sound ch2A_vst_chk_712 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_713 (by omega) (by omega))) else (if h : i < 70934 then (if h : i < 70855 then checkRangeFast_sound ch2A_vst_chk_714 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_715 (by omega) (by omega)) else (if h : i < 71008 then checkRangeFast_sound ch2A_vst_chk_716 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_717 (by omega) (by omega))))
                else
                  if h : i < 71272 then
                    (if h : i < 71139 then (if h : i < 71098 then checkRangeFast_sound ch2A_vst_chk_718 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_719 (by omega) (by omega)) else (if h : i < 71196 then checkRangeFast_sound ch2A_vst_chk_720 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_721 (by omega) (by omega)))
                  else
                    (if h : i < 71467 then (if h : i < 71338 then checkRangeFast_sound ch2A_vst_chk_722 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_723 (by omega) (by omega)) else (if h : i < 71570 then checkRangeFast_sound ch2A_vst_chk_724 (by omega) (by omega) else (if h : i < 71663 then checkRangeFast_sound ch2A_vst_chk_725 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_726 (by omega) (by omega))))
            else
              if h : i < 72981 then
                if h : i < 72214 then
                  (if h : i < 72008 then (if h : i < 71864 then (if h : i < 71772 then checkRangeFast_sound ch2A_vst_chk_727 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_728 (by omega) (by omega)) else (if h : i < 71938 then checkRangeFast_sound ch2A_vst_chk_729 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_730 (by omega) (by omega))) else (if h : i < 72121 then (if h : i < 72090 then checkRangeFast_sound ch2A_vst_chk_731 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_732 (by omega) (by omega)) else (if h : i < 72172 then checkRangeFast_sound ch2A_vst_chk_733 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_734 (by omega) (by omega))))
                else
                  if h : i < 72470 then
                    (if h : i < 72320 then (if h : i < 72257 then checkRangeFast_sound ch2A_vst_chk_735 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_736 (by omega) (by omega)) else (if h : i < 72374 then checkRangeFast_sound ch2A_vst_chk_737 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_738 (by omega) (by omega)))
                  else
                    (if h : i < 72711 then (if h : i < 72587 then checkRangeFast_sound ch2A_vst_chk_739 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_740 (by omega) (by omega)) else (if h : i < 72824 then checkRangeFast_sound ch2A_vst_chk_741 (by omega) (by omega) else (if h : i < 72920 then checkRangeFast_sound ch2A_vst_chk_742 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_743 (by omega) (by omega))))
              else
                if h : i < 73618 then
                  if h : i < 73287 then
                    (if h : i < 73130 then (if h : i < 73029 then checkRangeFast_sound ch2A_vst_chk_744 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_745 (by omega) (by omega)) else (if h : i < 73212 then checkRangeFast_sound ch2A_vst_chk_746 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_747 (by omega) (by omega)))
                  else
                    (if h : i < 73444 then (if h : i < 73379 then checkRangeFast_sound ch2A_vst_chk_748 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_749 (by omega) (by omega)) else (if h : i < 73482 then checkRangeFast_sound ch2A_vst_chk_750 (by omega) (by omega) else (if h : i < 73553 then checkRangeFast_sound ch2A_vst_chk_751 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_752 (by omega) (by omega))))
                else
                  if h : i < 73931 then
                    (if h : i < 73747 then (if h : i < 73681 then checkRangeFast_sound ch2A_vst_chk_753 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_754 (by omega) (by omega)) else (if h : i < 73825 then checkRangeFast_sound ch2A_vst_chk_755 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_756 (by omega) (by omega)))
                  else
                    (if h : i < 74239 then (if h : i < 74079 then checkRangeFast_sound ch2A_vst_chk_757 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_758 (by omega) (by omega)) else (if h : i < 74352 then checkRangeFast_sound ch2A_vst_chk_759 (by omega) (by omega) else (if h : i < 74446 then checkRangeFast_sound ch2A_vst_chk_760 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_761 (by omega) (by omega))))
          else
            if h : i < 77677 then
              if h : i < 75824 then
                if h : i < 75211 then
                  (if h : i < 74872 then (if h : i < 74652 then (if h : i < 74594 then checkRangeFast_sound ch2A_vst_chk_762 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_763 (by omega) (by omega)) else (if h : i < 74779 then checkRangeFast_sound ch2A_vst_chk_764 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_765 (by omega) (by omega))) else (if h : i < 75031 then (if h : i < 74940 then checkRangeFast_sound ch2A_vst_chk_766 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_767 (by omega) (by omega)) else (if h : i < 75132 then checkRangeFast_sound ch2A_vst_chk_768 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_769 (by omega) (by omega))))
                else
                  if h : i < 75420 then
                    (if h : i < 75311 then (if h : i < 75261 then checkRangeFast_sound ch2A_vst_chk_770 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_771 (by omega) (by omega)) else (if h : i < 75375 then checkRangeFast_sound ch2A_vst_chk_772 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_773 (by omega) (by omega)))
                  else
                    (if h : i < 75539 then (if h : i < 75486 then checkRangeFast_sound ch2A_vst_chk_774 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_775 (by omega) (by omega)) else (if h : i < 75615 then checkRangeFast_sound ch2A_vst_chk_776 (by omega) (by omega) else (if h : i < 75704 then checkRangeFast_sound ch2A_vst_chk_777 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_778 (by omega) (by omega))))
              else
                if h : i < 76703 then
                  if h : i < 76265 then
                    (if h : i < 76075 then (if h : i < 75954 then checkRangeFast_sound ch2A_vst_chk_779 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_780 (by omega) (by omega)) else (if h : i < 76168 then checkRangeFast_sound ch2A_vst_chk_781 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_782 (by omega) (by omega)))
                  else
                    (if h : i < 76400 then (if h : i < 76341 then checkRangeFast_sound ch2A_vst_chk_783 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_784 (by omega) (by omega)) else (if h : i < 76505 then checkRangeFast_sound ch2A_vst_chk_785 (by omega) (by omega) else (if h : i < 76619 then checkRangeFast_sound ch2A_vst_chk_786 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_787 (by omega) (by omega))))
                else
                  if h : i < 77049 then
                    (if h : i < 76895 then (if h : i < 76779 then checkRangeFast_sound ch2A_vst_chk_788 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_789 (by omega) (by omega)) else (if h : i < 76981 then checkRangeFast_sound ch2A_vst_chk_790 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_791 (by omega) (by omega)))
                  else
                    (if h : i < 77220 then (if h : i < 77127 then checkRangeFast_sound ch2A_vst_chk_792 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_793 (by omega) (by omega)) else (if h : i < 77329 then checkRangeFast_sound ch2A_vst_chk_794 (by omega) (by omega) else (if h : i < 77467 then checkRangeFast_sound ch2A_vst_chk_795 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_796 (by omega) (by omega))))
            else
              if h : i < 79703 then
                if h : i < 78700 then
                  (if h : i < 78180 then (if h : i < 77999 then (if h : i < 77856 then checkRangeFast_sound ch2A_vst_chk_797 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_798 (by omega) (by omega)) else (if h : i < 78094 then checkRangeFast_sound ch2A_vst_chk_799 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_800 (by omega) (by omega))) else (if h : i < 78454 then (if h : i < 78345 then checkRangeFast_sound ch2A_vst_chk_801 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_802 (by omega) (by omega)) else (if h : i < 78570 then checkRangeFast_sound ch2A_vst_chk_803 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_804 (by omega) (by omega))))
                else
                  if h : i < 79047 then
                    (if h : i < 78888 then (if h : i < 78820 then checkRangeFast_sound ch2A_vst_chk_805 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_806 (by omega) (by omega)) else (if h : i < 78972 then checkRangeFast_sound ch2A_vst_chk_807 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_808 (by omega) (by omega)))
                  else
                    (if h : i < 79224 then (if h : i < 79121 then checkRangeFast_sound ch2A_vst_chk_809 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_810 (by omega) (by omega)) else (if h : i < 79395 then checkRangeFast_sound ch2A_vst_chk_811 (by omega) (by omega) else (if h : i < 79578 then checkRangeFast_sound ch2A_vst_chk_812 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_813 (by omega) (by omega))))
              else
                if h : i < 80512 then
                  if h : i < 80110 then
                    (if h : i < 79875 then (if h : i < 79794 then checkRangeFast_sound ch2A_vst_chk_814 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_815 (by omega) (by omega)) else (if h : i < 80020 then checkRangeFast_sound ch2A_vst_chk_816 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_817 (by omega) (by omega)))
                  else
                    (if h : i < 80337 then (if h : i < 80224 then checkRangeFast_sound ch2A_vst_chk_818 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_819 (by omega) (by omega)) else (if h : i < 80398 then checkRangeFast_sound ch2A_vst_chk_820 (by omega) (by omega) else (if h : i < 80444 then checkRangeFast_sound ch2A_vst_chk_821 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_822 (by omega) (by omega))))
                else
                  if h : i < 80851 then
                    (if h : i < 80630 then (if h : i < 80571 then checkRangeFast_sound ch2A_vst_chk_823 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_824 (by omega) (by omega)) else (if h : i < 80742 then checkRangeFast_sound ch2A_vst_chk_825 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_826 (by omega) (by omega)))
                  else
                    (if h : i < 81054 then (if h : i < 80976 then checkRangeFast_sound ch2A_vst_chk_827 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_828 (by omega) (by omega)) else (if h : i < 81124 then checkRangeFast_sound ch2A_vst_chk_829 (by omega) (by omega) else (if h : i < 81214 then checkRangeFast_sound ch2A_vst_chk_830 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_831 (by omega) (by omega))))
      else
        if h : i < 94140 then
          if h : i < 87298 then
            if h : i < 84073 then
              if h : i < 82574 then
                if h : i < 81895 then
                  (if h : i < 81578 then (if h : i < 81491 then (if h : i < 81381 then checkRangeFast_sound ch2A_vst_chk_832 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_833 (by omega) (by omega)) else (if h : i < 81523 then checkRangeFast_sound ch2A_vst_chk_834 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_835 (by omega) (by omega))) else (if h : i < 81696 then (if h : i < 81630 then checkRangeFast_sound ch2A_vst_chk_836 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_837 (by omega) (by omega)) else (if h : i < 81791 then checkRangeFast_sound ch2A_vst_chk_838 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_839 (by omega) (by omega))))
                else
                  if h : i < 82236 then
                    (if h : i < 82061 then (if h : i < 81996 then checkRangeFast_sound ch2A_vst_chk_840 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_841 (by omega) (by omega)) else (if h : i < 82153 then checkRangeFast_sound ch2A_vst_chk_842 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_843 (by omega) (by omega)))
                  else
                    (if h : i < 82375 then (if h : i < 82314 then checkRangeFast_sound ch2A_vst_chk_844 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_845 (by omega) (by omega)) else (if h : i < 82437 then checkRangeFast_sound ch2A_vst_chk_846 (by omega) (by omega) else (if h : i < 82495 then checkRangeFast_sound ch2A_vst_chk_847 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_848 (by omega) (by omega))))
              else
                if h : i < 83281 then
                  (if h : i < 82919 then (if h : i < 82775 then (if h : i < 82692 then checkRangeFast_sound ch2A_vst_chk_849 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_850 (by omega) (by omega)) else (if h : i < 82844 then checkRangeFast_sound ch2A_vst_chk_851 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_852 (by omega) (by omega))) else (if h : i < 83072 then (if h : i < 83000 then checkRangeFast_sound ch2A_vst_chk_853 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_854 (by omega) (by omega)) else (if h : i < 83160 then checkRangeFast_sound ch2A_vst_chk_855 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_856 (by omega) (by omega))))
                else
                  if h : i < 83640 then
                    (if h : i < 83469 then (if h : i < 83389 then checkRangeFast_sound ch2A_vst_chk_857 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_858 (by omega) (by omega)) else (if h : i < 83549 then checkRangeFast_sound ch2A_vst_chk_859 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_860 (by omega) (by omega)))
                  else
                    (if h : i < 83809 then (if h : i < 83735 then checkRangeFast_sound ch2A_vst_chk_861 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_862 (by omega) (by omega)) else (if h : i < 83888 then checkRangeFast_sound ch2A_vst_chk_863 (by omega) (by omega) else (if h : i < 83993 then checkRangeFast_sound ch2A_vst_chk_864 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_865 (by omega) (by omega))))
            else
              if h : i < 85516 then
                if h : i < 84805 then
                  (if h : i < 84431 then (if h : i < 84276 then (if h : i < 84191 then checkRangeFast_sound ch2A_vst_chk_866 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_867 (by omega) (by omega)) else (if h : i < 84353 then checkRangeFast_sound ch2A_vst_chk_868 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_869 (by omega) (by omega))) else (if h : i < 84646 then (if h : i < 84569 then checkRangeFast_sound ch2A_vst_chk_870 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_871 (by omega) (by omega)) else (if h : i < 84724 then checkRangeFast_sound ch2A_vst_chk_872 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_873 (by omega) (by omega))))
                else
                  if h : i < 85153 then
                    (if h : i < 84933 then (if h : i < 84859 then checkRangeFast_sound ch2A_vst_chk_874 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_875 (by omega) (by omega)) else (if h : i < 85054 then checkRangeFast_sound ch2A_vst_chk_876 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_877 (by omega) (by omega)))
                  else
                    (if h : i < 85322 then (if h : i < 85235 then checkRangeFast_sound ch2A_vst_chk_878 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_879 (by omega) (by omega)) else (if h : i < 85406 then checkRangeFast_sound ch2A_vst_chk_880 (by omega) (by omega) else (if h : i < 85451 then checkRangeFast_sound ch2A_vst_chk_881 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_882 (by omega) (by omega))))
              else
                if h : i < 86310 then
                  if h : i < 85938 then
                    (if h : i < 85779 then (if h : i < 85610 then checkRangeFast_sound ch2A_vst_chk_883 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_884 (by omega) (by omega)) else (if h : i < 85880 then checkRangeFast_sound ch2A_vst_chk_885 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_886 (by omega) (by omega)))
                  else
                    (if h : i < 86090 then (if h : i < 86004 then checkRangeFast_sound ch2A_vst_chk_887 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_888 (by omega) (by omega)) else (if h : i < 86175 then checkRangeFast_sound ch2A_vst_chk_889 (by omega) (by omega) else (if h : i < 86240 then checkRangeFast_sound ch2A_vst_chk_890 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_891 (by omega) (by omega))))
                else
                  if h : i < 86824 then
                    (if h : i < 86508 then (if h : i < 86394 then checkRangeFast_sound ch2A_vst_chk_892 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_893 (by omega) (by omega)) else (if h : i < 86708 then checkRangeFast_sound ch2A_vst_chk_894 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_895 (by omega) (by omega)))
                  else
                    (if h : i < 86978 then (if h : i < 86911 then checkRangeFast_sound ch2A_vst_chk_896 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_897 (by omega) (by omega)) else (if h : i < 87108 then checkRangeFast_sound ch2A_vst_chk_898 (by omega) (by omega) else (if h : i < 87192 then checkRangeFast_sound ch2A_vst_chk_899 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_900 (by omega) (by omega))))
          else
            if h : i < 91014 then
              if h : i < 89093 then
                if h : i < 88075 then
                  (if h : i < 87561 then (if h : i < 87450 then (if h : i < 87382 then checkRangeFast_sound ch2A_vst_chk_901 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_902 (by omega) (by omega)) else (if h : i < 87497 then checkRangeFast_sound ch2A_vst_chk_903 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_904 (by omega) (by omega))) else (if h : i < 87879 then (if h : i < 87685 then checkRangeFast_sound ch2A_vst_chk_905 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_906 (by omega) (by omega)) else (if h : i < 87987 then checkRangeFast_sound ch2A_vst_chk_907 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_908 (by omega) (by omega))))
                else
                  if h : i < 88504 then
                    (if h : i < 88293 then (if h : i < 88189 then checkRangeFast_sound ch2A_vst_chk_909 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_910 (by omega) (by omega)) else (if h : i < 88393 then checkRangeFast_sound ch2A_vst_chk_911 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_912 (by omega) (by omega)))
                  else
                    (if h : i < 88660 then (if h : i < 88593 then checkRangeFast_sound ch2A_vst_chk_913 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_914 (by omega) (by omega)) else (if h : i < 88779 then checkRangeFast_sound ch2A_vst_chk_915 (by omega) (by omega) else (if h : i < 88978 then checkRangeFast_sound ch2A_vst_chk_916 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_917 (by omega) (by omega))))
              else
                if h : i < 90167 then
                  if h : i < 89553 then
                    (if h : i < 89319 then (if h : i < 89176 then checkRangeFast_sound ch2A_vst_chk_918 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_919 (by omega) (by omega)) else (if h : i < 89445 then checkRangeFast_sound ch2A_vst_chk_920 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_921 (by omega) (by omega)))
                  else
                    (if h : i < 89749 then (if h : i < 89638 then checkRangeFast_sound ch2A_vst_chk_922 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_923 (by omega) (by omega)) else (if h : i < 89935 then checkRangeFast_sound ch2A_vst_chk_924 (by omega) (by omega) else (if h : i < 90039 then checkRangeFast_sound ch2A_vst_chk_925 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_926 (by omega) (by omega))))
                else
                  if h : i < 90548 then
                    (if h : i < 90360 then (if h : i < 90290 then checkRangeFast_sound ch2A_vst_chk_927 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_928 (by omega) (by omega)) else (if h : i < 90426 then checkRangeFast_sound ch2A_vst_chk_929 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_930 (by omega) (by omega)))
                  else
                    (if h : i < 90739 then (if h : i < 90662 then checkRangeFast_sound ch2A_vst_chk_931 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_932 (by omega) (by omega)) else (if h : i < 90844 then checkRangeFast_sound ch2A_vst_chk_933 (by omega) (by omega) else (if h : i < 90946 then checkRangeFast_sound ch2A_vst_chk_934 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_935 (by omega) (by omega))))
            else
              if h : i < 92478 then
                if h : i < 91656 then
                  (if h : i < 91330 then (if h : i < 91173 then (if h : i < 91098 then checkRangeFast_sound ch2A_vst_chk_936 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_937 (by omega) (by omega)) else (if h : i < 91252 then checkRangeFast_sound ch2A_vst_chk_938 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_939 (by omega) (by omega))) else (if h : i < 91475 then (if h : i < 91417 then checkRangeFast_sound ch2A_vst_chk_940 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_941 (by omega) (by omega)) else (if h : i < 91565 then checkRangeFast_sound ch2A_vst_chk_942 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_943 (by omega) (by omega))))
                else
                  if h : i < 92000 then
                    (if h : i < 91822 then (if h : i < 91746 then checkRangeFast_sound ch2A_vst_chk_944 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_945 (by omega) (by omega)) else (if h : i < 91916 then checkRangeFast_sound ch2A_vst_chk_946 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_947 (by omega) (by omega)))
                  else
                    (if h : i < 92195 then (if h : i < 92070 then checkRangeFast_sound ch2A_vst_chk_948 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_949 (by omega) (by omega)) else (if h : i < 92299 then checkRangeFast_sound ch2A_vst_chk_950 (by omega) (by omega) else (if h : i < 92397 then checkRangeFast_sound ch2A_vst_chk_951 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_952 (by omega) (by omega))))
              else
                if h : i < 93279 then
                  if h : i < 92853 then
                    (if h : i < 92660 then (if h : i < 92583 then checkRangeFast_sound ch2A_vst_chk_953 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_954 (by omega) (by omega)) else (if h : i < 92776 then checkRangeFast_sound ch2A_vst_chk_955 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_956 (by omega) (by omega)))
                  else
                    (if h : i < 93059 then (if h : i < 92925 then checkRangeFast_sound ch2A_vst_chk_957 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_958 (by omega) (by omega)) else (if h : i < 93143 then checkRangeFast_sound ch2A_vst_chk_959 (by omega) (by omega) else (if h : i < 93209 then checkRangeFast_sound ch2A_vst_chk_960 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_961 (by omega) (by omega))))
                else
                  if h : i < 93660 then
                    (if h : i < 93512 then (if h : i < 93414 then checkRangeFast_sound ch2A_vst_chk_962 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_963 (by omega) (by omega)) else (if h : i < 93583 then checkRangeFast_sound ch2A_vst_chk_964 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_965 (by omega) (by omega)))
                  else
                    (if h : i < 93907 then (if h : i < 93808 then checkRangeFast_sound ch2A_vst_chk_966 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_967 (by omega) (by omega)) else (if h : i < 93985 then checkRangeFast_sound ch2A_vst_chk_968 (by omega) (by omega) else (if h : i < 94053 then checkRangeFast_sound ch2A_vst_chk_969 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_970 (by omega) (by omega))))
        else
          if h : i < 101799 then
            if h : i < 98043 then
              if h : i < 96106 then
                if h : i < 95087 then
                  (if h : i < 94624 then (if h : i < 94414 then (if h : i < 94321 then checkRangeFast_sound ch2A_vst_chk_971 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_972 (by omega) (by omega)) else (if h : i < 94533 then checkRangeFast_sound ch2A_vst_chk_973 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_974 (by omega) (by omega))) else (if h : i < 94798 then (if h : i < 94702 then checkRangeFast_sound ch2A_vst_chk_975 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_976 (by omega) (by omega)) else (if h : i < 94990 then checkRangeFast_sound ch2A_vst_chk_977 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_978 (by omega) (by omega))))
                else
                  if h : i < 95471 then
                    (if h : i < 95332 then (if h : i < 95220 then checkRangeFast_sound ch2A_vst_chk_979 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_980 (by omega) (by omega)) else (if h : i < 95395 then checkRangeFast_sound ch2A_vst_chk_981 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_982 (by omega) (by omega)))
                  else
                    (if h : i < 95731 then (if h : i < 95561 then checkRangeFast_sound ch2A_vst_chk_983 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_984 (by omega) (by omega)) else (if h : i < 95878 then checkRangeFast_sound ch2A_vst_chk_985 (by omega) (by omega) else (if h : i < 96005 then checkRangeFast_sound ch2A_vst_chk_986 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_987 (by omega) (by omega))))
              else
                if h : i < 97024 then
                  (if h : i < 96489 then (if h : i < 96291 then (if h : i < 96208 then checkRangeFast_sound ch2A_vst_chk_988 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_989 (by omega) (by omega)) else (if h : i < 96375 then checkRangeFast_sound ch2A_vst_chk_990 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_991 (by omega) (by omega))) else (if h : i < 96808 then (if h : i < 96697 then checkRangeFast_sound ch2A_vst_chk_992 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_993 (by omega) (by omega)) else (if h : i < 96928 then checkRangeFast_sound ch2A_vst_chk_994 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_995 (by omega) (by omega))))
                else
                  if h : i < 97397 then
                    (if h : i < 97236 then (if h : i < 97131 then checkRangeFast_sound ch2A_vst_chk_996 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_997 (by omega) (by omega)) else (if h : i < 97310 then checkRangeFast_sound ch2A_vst_chk_998 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_999 (by omega) (by omega)))
                  else
                    (if h : i < 97700 then (if h : i < 97510 then checkRangeFast_sound ch2A_vst_chk_1000 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1001 (by omega) (by omega)) else (if h : i < 97831 then checkRangeFast_sound ch2A_vst_chk_1002 (by omega) (by omega) else (if h : i < 97921 then checkRangeFast_sound ch2A_vst_chk_1003 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1004 (by omega) (by omega))))
            else
              if h : i < 99861 then
                if h : i < 98939 then
                  (if h : i < 98413 then (if h : i < 98252 then (if h : i < 98148 then checkRangeFast_sound ch2A_vst_chk_1005 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1006 (by omega) (by omega)) else (if h : i < 98318 then checkRangeFast_sound ch2A_vst_chk_1007 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1008 (by omega) (by omega))) else (if h : i < 98738 then (if h : i < 98510 then checkRangeFast_sound ch2A_vst_chk_1009 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1010 (by omega) (by omega)) else (if h : i < 98849 then checkRangeFast_sound ch2A_vst_chk_1011 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1012 (by omega) (by omega))))
                else
                  if h : i < 99316 then
                    (if h : i < 99155 then (if h : i < 99068 then checkRangeFast_sound ch2A_vst_chk_1013 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1014 (by omega) (by omega)) else (if h : i < 99259 then checkRangeFast_sound ch2A_vst_chk_1015 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1016 (by omega) (by omega)))
                  else
                    (if h : i < 99460 then (if h : i < 99384 then checkRangeFast_sound ch2A_vst_chk_1017 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1018 (by omega) (by omega)) else (if h : i < 99544 then checkRangeFast_sound ch2A_vst_chk_1019 (by omega) (by omega) else (if h : i < 99732 then checkRangeFast_sound ch2A_vst_chk_1020 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1021 (by omega) (by omega))))
              else
                if h : i < 100734 then
                  if h : i < 100270 then
                    (if h : i < 100057 then (if h : i < 99945 then checkRangeFast_sound ch2A_vst_chk_1022 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1023 (by omega) (by omega)) else (if h : i < 100161 then checkRangeFast_sound ch2A_vst_chk_1024 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1025 (by omega) (by omega)))
                  else
                    (if h : i < 100429 then (if h : i < 100372 then checkRangeFast_sound ch2A_vst_chk_1026 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1027 (by omega) (by omega)) else (if h : i < 100517 then checkRangeFast_sound ch2A_vst_chk_1028 (by omega) (by omega) else (if h : i < 100609 then checkRangeFast_sound ch2A_vst_chk_1029 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1030 (by omega) (by omega))))
                else
                  if h : i < 101305 then
                    (if h : i < 101096 then (if h : i < 100952 then checkRangeFast_sound ch2A_vst_chk_1031 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1032 (by omega) (by omega)) else (if h : i < 101159 then checkRangeFast_sound ch2A_vst_chk_1033 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1034 (by omega) (by omega)))
                  else
                    (if h : i < 101508 then (if h : i < 101401 then checkRangeFast_sound ch2A_vst_chk_1035 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1036 (by omega) (by omega)) else (if h : i < 101645 then checkRangeFast_sound ch2A_vst_chk_1037 (by omega) (by omega) else (if h : i < 101716 then checkRangeFast_sound ch2A_vst_chk_1038 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1039 (by omega) (by omega))))
          else
            if h : i < 106271 then
              if h : i < 103970 then
                if h : i < 102813 then
                  (if h : i < 102345 then (if h : i < 101995 then (if h : i < 101890 then checkRangeFast_sound ch2A_vst_chk_1040 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1041 (by omega) (by omega)) else (if h : i < 102178 then checkRangeFast_sound ch2A_vst_chk_1042 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1043 (by omega) (by omega))) else (if h : i < 102560 then (if h : i < 102476 then checkRangeFast_sound ch2A_vst_chk_1044 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1045 (by omega) (by omega)) else (if h : i < 102717 then checkRangeFast_sound ch2A_vst_chk_1046 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1047 (by omega) (by omega))))
                else
                  if h : i < 103221 then
                    (if h : i < 103048 then (if h : i < 102949 then checkRangeFast_sound ch2A_vst_chk_1048 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1049 (by omega) (by omega)) else (if h : i < 103131 then checkRangeFast_sound ch2A_vst_chk_1050 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1051 (by omega) (by omega)))
                  else
                    (if h : i < 103441 then (if h : i < 103308 then checkRangeFast_sound ch2A_vst_chk_1052 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1053 (by omega) (by omega)) else (if h : i < 103690 then checkRangeFast_sound ch2A_vst_chk_1054 (by omega) (by omega) else (if h : i < 103866 then checkRangeFast_sound ch2A_vst_chk_1055 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1056 (by omega) (by omega))))
              else
                if h : i < 104981 then
                  if h : i < 104482 then
                    (if h : i < 104236 then (if h : i < 104110 then checkRangeFast_sound ch2A_vst_chk_1057 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1058 (by omega) (by omega)) else (if h : i < 104341 then checkRangeFast_sound ch2A_vst_chk_1059 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1060 (by omega) (by omega)))
                  else
                    (if h : i < 104659 then (if h : i < 104583 then checkRangeFast_sound ch2A_vst_chk_1061 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1062 (by omega) (by omega)) else (if h : i < 104758 then checkRangeFast_sound ch2A_vst_chk_1063 (by omega) (by omega) else (if h : i < 104850 then checkRangeFast_sound ch2A_vst_chk_1064 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1065 (by omega) (by omega))))
                else
                  if h : i < 105642 then
                    (if h : i < 105411 then (if h : i < 105237 then checkRangeFast_sound ch2A_vst_chk_1066 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1067 (by omega) (by omega)) else (if h : i < 105540 then checkRangeFast_sound ch2A_vst_chk_1068 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1069 (by omega) (by omega)))
                  else
                    (if h : i < 105924 then (if h : i < 105816 then checkRangeFast_sound ch2A_vst_chk_1070 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1071 (by omega) (by omega)) else (if h : i < 106068 then checkRangeFast_sound ch2A_vst_chk_1072 (by omega) (by omega) else (if h : i < 106189 then checkRangeFast_sound ch2A_vst_chk_1073 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1074 (by omega) (by omega))))
            else
              if h : i < 108422 then
                if h : i < 107394 then
                  (if h : i < 106838 then (if h : i < 106464 then (if h : i < 106370 then checkRangeFast_sound ch2A_vst_chk_1075 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1076 (by omega) (by omega)) else (if h : i < 106591 then checkRangeFast_sound ch2A_vst_chk_1077 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1078 (by omega) (by omega))) else (if h : i < 107152 then (if h : i < 107016 then checkRangeFast_sound ch2A_vst_chk_1079 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1080 (by omega) (by omega)) else (if h : i < 107231 then checkRangeFast_sound ch2A_vst_chk_1081 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1082 (by omega) (by omega))))
                else
                  if h : i < 107840 then
                    (if h : i < 107611 then (if h : i < 107488 then checkRangeFast_sound ch2A_vst_chk_1083 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1084 (by omega) (by omega)) else (if h : i < 107749 then checkRangeFast_sound ch2A_vst_chk_1085 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1086 (by omega) (by omega)))
                  else
                    (if h : i < 108014 then (if h : i < 107923 then checkRangeFast_sound ch2A_vst_chk_1087 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1088 (by omega) (by omega)) else (if h : i < 108086 then checkRangeFast_sound ch2A_vst_chk_1089 (by omega) (by omega) else (if h : i < 108205 then checkRangeFast_sound ch2A_vst_chk_1090 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1091 (by omega) (by omega))))
              else
                if h : i < 109444 then
                  if h : i < 108953 then
                    (if h : i < 108703 then (if h : i < 108581 then checkRangeFast_sound ch2A_vst_chk_1092 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1093 (by omega) (by omega)) else (if h : i < 108806 then checkRangeFast_sound ch2A_vst_chk_1094 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1095 (by omega) (by omega)))
                  else
                    (if h : i < 109159 then (if h : i < 109050 then checkRangeFast_sound ch2A_vst_chk_1096 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1097 (by omega) (by omega)) else (if h : i < 109280 then checkRangeFast_sound ch2A_vst_chk_1098 (by omega) (by omega) else (if h : i < 109362 then checkRangeFast_sound ch2A_vst_chk_1099 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1100 (by omega) (by omega))))
                else
                  if h : i < 110000 then
                    (if h : i < 109625 then (if h : i < 109526 then checkRangeFast_sound ch2A_vst_chk_1101 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1102 (by omega) (by omega)) else (if h : i < 109814 then checkRangeFast_sound ch2A_vst_chk_1103 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1104 (by omega) (by omega)))
                  else
                    (if h : i < 110223 then (if h : i < 110134 then checkRangeFast_sound ch2A_vst_chk_1105 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1106 (by omega) (by omega)) else (if h : i < 110369 then checkRangeFast_sound ch2A_vst_chk_1107 (by omega) (by omega) else (if h : i < 110458 then checkRangeFast_sound ch2A_vst_chk_1108 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1109 (by omega) (by omega))))

private theorem ch2A_vst_all_2 : ∀ i, 110563 ≤ i → i < 175759 → (checkVStepAt ch2A_Ns ch2A_Nrcp ch2A_vecs ch2A_stepTbl ch2A_vStep) i = true := fun i hlo hi =>
      if h : i < 142120 then
        if h : i < 125560 then
          if h : i < 118509 then
            if h : i < 114501 then
              if h : i < 112572 then
                if h : i < 111534 then
                  (if h : i < 110952 then (if h : i < 110776 then (if h : i < 110694 then checkRangeFast_sound ch2A_vst_chk_1110 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1111 (by omega) (by omega)) else (if h : i < 110869 then checkRangeFast_sound ch2A_vst_chk_1112 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1113 (by omega) (by omega))) else (if h : i < 111318 then (if h : i < 111110 then checkRangeFast_sound ch2A_vst_chk_1114 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1115 (by omega) (by omega)) else (if h : i < 111431 then checkRangeFast_sound ch2A_vst_chk_1116 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1117 (by omega) (by omega))))
                else
                  if h : i < 111992 then
                    (if h : i < 111777 then (if h : i < 111676 then checkRangeFast_sound ch2A_vst_chk_1118 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1119 (by omega) (by omega)) else (if h : i < 111903 then checkRangeFast_sound ch2A_vst_chk_1120 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1121 (by omega) (by omega)))
                  else
                    (if h : i < 112167 then (if h : i < 112075 then checkRangeFast_sound ch2A_vst_chk_1122 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1123 (by omega) (by omega)) else (if h : i < 112227 then checkRangeFast_sound ch2A_vst_chk_1124 (by omega) (by omega) else (if h : i < 112345 then checkRangeFast_sound ch2A_vst_chk_1125 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1126 (by omega) (by omega))))
              else
                if h : i < 113431 then
                  (if h : i < 113031 then (if h : i < 112791 then (if h : i < 112707 then checkRangeFast_sound ch2A_vst_chk_1127 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1128 (by omega) (by omega)) else (if h : i < 112939 then checkRangeFast_sound ch2A_vst_chk_1129 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1130 (by omega) (by omega))) else (if h : i < 113262 then (if h : i < 113164 then checkRangeFast_sound ch2A_vst_chk_1131 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1132 (by omega) (by omega)) else (if h : i < 113344 then checkRangeFast_sound ch2A_vst_chk_1133 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1134 (by omega) (by omega))))
                else
                  if h : i < 113982 then
                    (if h : i < 113710 then (if h : i < 113512 then checkRangeFast_sound ch2A_vst_chk_1135 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1136 (by omega) (by omega)) else (if h : i < 113859 then checkRangeFast_sound ch2A_vst_chk_1137 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1138 (by omega) (by omega)))
                  else
                    (if h : i < 114201 then (if h : i < 114072 then checkRangeFast_sound ch2A_vst_chk_1139 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1140 (by omega) (by omega)) else (if h : i < 114305 then checkRangeFast_sound ch2A_vst_chk_1141 (by omega) (by omega) else (if h : i < 114422 then checkRangeFast_sound ch2A_vst_chk_1142 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1143 (by omega) (by omega))))
            else
              if h : i < 116478 then
                if h : i < 115486 then
                  (if h : i < 115010 then (if h : i < 114673 then (if h : i < 114583 then checkRangeFast_sound ch2A_vst_chk_1144 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1145 (by omega) (by omega)) else (if h : i < 114808 then checkRangeFast_sound ch2A_vst_chk_1146 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1147 (by omega) (by omega))) else (if h : i < 115256 then (if h : i < 115118 then checkRangeFast_sound ch2A_vst_chk_1148 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1149 (by omega) (by omega)) else (if h : i < 115365 then checkRangeFast_sound ch2A_vst_chk_1150 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1151 (by omega) (by omega))))
                else
                  if h : i < 115849 then
                    (if h : i < 115653 then (if h : i < 115572 then checkRangeFast_sound ch2A_vst_chk_1152 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1153 (by omega) (by omega)) else (if h : i < 115730 then checkRangeFast_sound ch2A_vst_chk_1154 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1155 (by omega) (by omega)))
                  else
                    (if h : i < 116144 then (if h : i < 116037 then checkRangeFast_sound ch2A_vst_chk_1156 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1157 (by omega) (by omega)) else (if h : i < 116265 then checkRangeFast_sound ch2A_vst_chk_1158 (by omega) (by omega) else (if h : i < 116387 then checkRangeFast_sound ch2A_vst_chk_1159 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1160 (by omega) (by omega))))
              else
                if h : i < 117455 then
                  if h : i < 116945 then
                    (if h : i < 116678 then (if h : i < 116571 then checkRangeFast_sound ch2A_vst_chk_1161 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1162 (by omega) (by omega)) else (if h : i < 116845 then checkRangeFast_sound ch2A_vst_chk_1163 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1164 (by omega) (by omega)))
                  else
                    (if h : i < 117156 then (if h : i < 117045 then checkRangeFast_sound ch2A_vst_chk_1165 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1166 (by omega) (by omega)) else (if h : i < 117221 then checkRangeFast_sound ch2A_vst_chk_1167 (by omega) (by omega) else (if h : i < 117316 then checkRangeFast_sound ch2A_vst_chk_1168 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1169 (by omega) (by omega))))
                else
                  if h : i < 117854 then
                    (if h : i < 117638 then (if h : i < 117544 then checkRangeFast_sound ch2A_vst_chk_1170 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1171 (by omega) (by omega)) else (if h : i < 117701 then checkRangeFast_sound ch2A_vst_chk_1172 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1173 (by omega) (by omega)))
                  else
                    (if h : i < 118098 then (if h : i < 117978 then checkRangeFast_sound ch2A_vst_chk_1174 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1175 (by omega) (by omega)) else (if h : i < 118199 then checkRangeFast_sound ch2A_vst_chk_1176 (by omega) (by omega) else (if h : i < 118406 then checkRangeFast_sound ch2A_vst_chk_1177 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1178 (by omega) (by omega))))
          else
            if h : i < 121980 then
              if h : i < 120502 then
                if h : i < 119453 then
                  (if h : i < 118951 then (if h : i < 118720 then (if h : i < 118617 then checkRangeFast_sound ch2A_vst_chk_1179 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1180 (by omega) (by omega)) else (if h : i < 118812 then checkRangeFast_sound ch2A_vst_chk_1181 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1182 (by omega) (by omega))) else (if h : i < 119213 then (if h : i < 119051 then checkRangeFast_sound ch2A_vst_chk_1183 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1184 (by omega) (by omega)) else (if h : i < 119343 then checkRangeFast_sound ch2A_vst_chk_1185 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1186 (by omega) (by omega))))
                else
                  if h : i < 119931 then
                    (if h : i < 119661 then (if h : i < 119537 then checkRangeFast_sound ch2A_vst_chk_1187 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1188 (by omega) (by omega)) else (if h : i < 119787 then checkRangeFast_sound ch2A_vst_chk_1189 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1190 (by omega) (by omega)))
                  else
                    (if h : i < 120187 then (if h : i < 120066 then checkRangeFast_sound ch2A_vst_chk_1191 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1192 (by omega) (by omega)) else (if h : i < 120278 then checkRangeFast_sound ch2A_vst_chk_1193 (by omega) (by omega) else (if h : i < 120382 then checkRangeFast_sound ch2A_vst_chk_1194 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1195 (by omega) (by omega))))
              else
                if h : i < 121188 then
                  (if h : i < 120849 then (if h : i < 120678 then (if h : i < 120574 then checkRangeFast_sound ch2A_vst_chk_1196 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1197 (by omega) (by omega)) else (if h : i < 120746 then checkRangeFast_sound ch2A_vst_chk_1198 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1199 (by omega) (by omega))) else (if h : i < 121006 then (if h : i < 120942 then checkRangeFast_sound ch2A_vst_chk_1200 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1201 (by omega) (by omega)) else (if h : i < 121107 then checkRangeFast_sound ch2A_vst_chk_1202 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1203 (by omega) (by omega))))
                else
                  if h : i < 121512 then
                    (if h : i < 121317 then (if h : i < 121265 then checkRangeFast_sound ch2A_vst_chk_1204 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1205 (by omega) (by omega)) else (if h : i < 121382 then checkRangeFast_sound ch2A_vst_chk_1206 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1207 (by omega) (by omega)))
                  else
                    (if h : i < 121681 then (if h : i < 121605 then checkRangeFast_sound ch2A_vst_chk_1208 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1209 (by omega) (by omega)) else (if h : i < 121739 then checkRangeFast_sound ch2A_vst_chk_1210 (by omega) (by omega) else (if h : i < 121833 then checkRangeFast_sound ch2A_vst_chk_1211 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1212 (by omega) (by omega))))
            else
              if h : i < 123641 then
                if h : i < 122734 then
                  (if h : i < 122299 then (if h : i < 122174 then (if h : i < 122082 then checkRangeFast_sound ch2A_vst_chk_1213 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1214 (by omega) (by omega)) else (if h : i < 122237 then checkRangeFast_sound ch2A_vst_chk_1215 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1216 (by omega) (by omega))) else (if h : i < 122544 then (if h : i < 122416 then checkRangeFast_sound ch2A_vst_chk_1217 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1218 (by omega) (by omega)) else (if h : i < 122627 then checkRangeFast_sound ch2A_vst_chk_1219 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1220 (by omega) (by omega))))
                else
                  if h : i < 123128 then
                    (if h : i < 122901 then (if h : i < 122836 then checkRangeFast_sound ch2A_vst_chk_1221 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1222 (by omega) (by omega)) else (if h : i < 122982 then checkRangeFast_sound ch2A_vst_chk_1223 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1224 (by omega) (by omega)))
                  else
                    (if h : i < 123328 then (if h : i < 123257 then checkRangeFast_sound ch2A_vst_chk_1225 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1226 (by omega) (by omega)) else (if h : i < 123446 then checkRangeFast_sound ch2A_vst_chk_1227 (by omega) (by omega) else (if h : i < 123554 then checkRangeFast_sound ch2A_vst_chk_1228 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1229 (by omega) (by omega))))
              else
                if h : i < 124591 then
                  if h : i < 124121 then
                    (if h : i < 123814 then (if h : i < 123718 then checkRangeFast_sound ch2A_vst_chk_1230 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1231 (by omega) (by omega)) else (if h : i < 123989 then checkRangeFast_sound ch2A_vst_chk_1232 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1233 (by omega) (by omega)))
                  else
                    (if h : i < 124346 then (if h : i < 124228 then checkRangeFast_sound ch2A_vst_chk_1234 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1235 (by omega) (by omega)) else (if h : i < 124458 then checkRangeFast_sound ch2A_vst_chk_1236 (by omega) (by omega) else (if h : i < 124522 then checkRangeFast_sound ch2A_vst_chk_1237 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1238 (by omega) (by omega))))
                else
                  if h : i < 125080 then
                    (if h : i < 124870 then (if h : i < 124686 then checkRangeFast_sound ch2A_vst_chk_1239 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1240 (by omega) (by omega)) else (if h : i < 124996 then checkRangeFast_sound ch2A_vst_chk_1241 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1242 (by omega) (by omega)))
                  else
                    (if h : i < 125301 then (if h : i < 125207 then checkRangeFast_sound ch2A_vst_chk_1243 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1244 (by omega) (by omega)) else (if h : i < 125414 then checkRangeFast_sound ch2A_vst_chk_1245 (by omega) (by omega) else (if h : i < 125476 then checkRangeFast_sound ch2A_vst_chk_1246 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1247 (by omega) (by omega))))
        else
          if h : i < 133895 then
            if h : i < 130012 then
              if h : i < 127715 then
                if h : i < 126503 then
                  (if h : i < 126122 then (if h : i < 125871 then (if h : i < 125659 then checkRangeFast_sound ch2A_vst_chk_1248 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1249 (by omega) (by omega)) else (if h : i < 125979 then checkRangeFast_sound ch2A_vst_chk_1250 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1251 (by omega) (by omega))) else (if h : i < 126332 then (if h : i < 126233 then checkRangeFast_sound ch2A_vst_chk_1252 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1253 (by omega) (by omega)) else (if h : i < 126416 then checkRangeFast_sound ch2A_vst_chk_1254 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1255 (by omega) (by omega))))
                else
                  if h : i < 127115 then
                    (if h : i < 126855 then (if h : i < 126690 then checkRangeFast_sound ch2A_vst_chk_1256 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1257 (by omega) (by omega)) else (if h : i < 126976 then checkRangeFast_sound ch2A_vst_chk_1258 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1259 (by omega) (by omega)))
                  else
                    (if h : i < 127296 then (if h : i < 127228 then checkRangeFast_sound ch2A_vst_chk_1260 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1261 (by omega) (by omega)) else (if h : i < 127390 then checkRangeFast_sound ch2A_vst_chk_1262 (by omega) (by omega) else (if h : i < 127602 then checkRangeFast_sound ch2A_vst_chk_1263 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1264 (by omega) (by omega))))
              else
                if h : i < 128738 then
                  (if h : i < 128178 then (if h : i < 127975 then (if h : i < 127844 then checkRangeFast_sound ch2A_vst_chk_1265 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1266 (by omega) (by omega)) else (if h : i < 128052 then checkRangeFast_sound ch2A_vst_chk_1267 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1268 (by omega) (by omega))) else (if h : i < 128514 then (if h : i < 128385 then checkRangeFast_sound ch2A_vst_chk_1269 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1270 (by omega) (by omega)) else (if h : i < 128646 then checkRangeFast_sound ch2A_vst_chk_1271 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1272 (by omega) (by omega))))
                else
                  if h : i < 129322 then
                    (if h : i < 129076 then (if h : i < 128936 then checkRangeFast_sound ch2A_vst_chk_1273 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1274 (by omega) (by omega)) else (if h : i < 129211 then checkRangeFast_sound ch2A_vst_chk_1275 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1276 (by omega) (by omega)))
                  else
                    (if h : i < 129645 then (if h : i < 129497 then checkRangeFast_sound ch2A_vst_chk_1277 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1278 (by omega) (by omega)) else (if h : i < 129724 then checkRangeFast_sound ch2A_vst_chk_1279 (by omega) (by omega) else (if h : i < 129890 then checkRangeFast_sound ch2A_vst_chk_1280 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1281 (by omega) (by omega))))
            else
              if h : i < 131984 then
                if h : i < 131085 then
                  (if h : i < 130501 then (if h : i < 130244 then (if h : i < 130102 then checkRangeFast_sound ch2A_vst_chk_1282 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1283 (by omega) (by omega)) else (if h : i < 130363 then checkRangeFast_sound ch2A_vst_chk_1284 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1285 (by omega) (by omega))) else (if h : i < 130772 then (if h : i < 130622 then checkRangeFast_sound ch2A_vst_chk_1286 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1287 (by omega) (by omega)) else (if h : i < 130920 then checkRangeFast_sound ch2A_vst_chk_1288 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1289 (by omega) (by omega))))
                else
                  if h : i < 131420 then
                    (if h : i < 131258 then (if h : i < 131176 then checkRangeFast_sound ch2A_vst_chk_1290 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1291 (by omega) (by omega)) else (if h : i < 131355 then checkRangeFast_sound ch2A_vst_chk_1292 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1293 (by omega) (by omega)))
                  else
                    (if h : i < 131643 then (if h : i < 131550 then checkRangeFast_sound ch2A_vst_chk_1294 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1295 (by omega) (by omega)) else (if h : i < 131718 then checkRangeFast_sound ch2A_vst_chk_1296 (by omega) (by omega) else (if h : i < 131859 then checkRangeFast_sound ch2A_vst_chk_1297 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1298 (by omega) (by omega))))
              else
                if h : i < 132866 then
                  if h : i < 132413 then
                    (if h : i < 132157 then (if h : i < 132078 then checkRangeFast_sound ch2A_vst_chk_1299 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1300 (by omega) (by omega)) else (if h : i < 132279 then checkRangeFast_sound ch2A_vst_chk_1301 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1302 (by omega) (by omega)))
                  else
                    (if h : i < 132590 then (if h : i < 132511 then checkRangeFast_sound ch2A_vst_chk_1303 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1304 (by omega) (by omega)) else (if h : i < 132682 then checkRangeFast_sound ch2A_vst_chk_1305 (by omega) (by omega) else (if h : i < 132756 then checkRangeFast_sound ch2A_vst_chk_1306 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1307 (by omega) (by omega))))
                else
                  if h : i < 133338 then
                    (if h : i < 133135 then (if h : i < 133038 then checkRangeFast_sound ch2A_vst_chk_1308 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1309 (by omega) (by omega)) else (if h : i < 133232 then checkRangeFast_sound ch2A_vst_chk_1310 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1311 (by omega) (by omega)))
                  else
                    (if h : i < 133509 then (if h : i < 133439 then checkRangeFast_sound ch2A_vst_chk_1312 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1313 (by omega) (by omega)) else (if h : i < 133587 then checkRangeFast_sound ch2A_vst_chk_1314 (by omega) (by omega) else (if h : i < 133694 then checkRangeFast_sound ch2A_vst_chk_1315 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1316 (by omega) (by omega))))
          else
            if h : i < 137874 then
              if h : i < 135810 then
                if h : i < 134721 then
                  (if h : i < 134389 then (if h : i < 134168 then (if h : i < 134059 then checkRangeFast_sound ch2A_vst_chk_1317 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1318 (by omega) (by omega)) else (if h : i < 134285 then checkRangeFast_sound ch2A_vst_chk_1319 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1320 (by omega) (by omega))) else (if h : i < 134583 then (if h : i < 134474 then checkRangeFast_sound ch2A_vst_chk_1321 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1322 (by omega) (by omega)) else (if h : i < 134652 then checkRangeFast_sound ch2A_vst_chk_1323 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1324 (by omega) (by omega))))
                else
                  if h : i < 135255 then
                    (if h : i < 134931 then (if h : i < 134805 then checkRangeFast_sound ch2A_vst_chk_1325 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1326 (by omega) (by omega)) else (if h : i < 135121 then checkRangeFast_sound ch2A_vst_chk_1327 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1328 (by omega) (by omega)))
                  else
                    (if h : i < 135477 then (if h : i < 135361 then checkRangeFast_sound ch2A_vst_chk_1329 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1330 (by omega) (by omega)) else (if h : i < 135599 then checkRangeFast_sound ch2A_vst_chk_1331 (by omega) (by omega) else (if h : i < 135692 then checkRangeFast_sound ch2A_vst_chk_1332 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1333 (by omega) (by omega))))
              else
                if h : i < 136868 then
                  if h : i < 136140 then
                    (if h : i < 135973 then (if h : i < 135896 then checkRangeFast_sound ch2A_vst_chk_1334 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1335 (by omega) (by omega)) else (if h : i < 136049 then checkRangeFast_sound ch2A_vst_chk_1336 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1337 (by omega) (by omega)))
                  else
                    (if h : i < 136509 then (if h : i < 136264 then checkRangeFast_sound ch2A_vst_chk_1338 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1339 (by omega) (by omega)) else (if h : i < 136662 then checkRangeFast_sound ch2A_vst_chk_1340 (by omega) (by omega) else (if h : i < 136768 then checkRangeFast_sound ch2A_vst_chk_1341 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1342 (by omega) (by omega))))
                else
                  if h : i < 137363 then
                    (if h : i < 137114 then (if h : i < 137031 then checkRangeFast_sound ch2A_vst_chk_1343 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1344 (by omega) (by omega)) else (if h : i < 137219 then checkRangeFast_sound ch2A_vst_chk_1345 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1346 (by omega) (by omega)))
                  else
                    (if h : i < 137540 then (if h : i < 137453 then checkRangeFast_sound ch2A_vst_chk_1347 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1348 (by omega) (by omega)) else (if h : i < 137632 then checkRangeFast_sound ch2A_vst_chk_1349 (by omega) (by omega) else (if h : i < 137723 then checkRangeFast_sound ch2A_vst_chk_1350 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1351 (by omega) (by omega))))
            else
              if h : i < 139999 then
                if h : i < 138928 then
                  (if h : i < 138430 then (if h : i < 138248 then (if h : i < 138128 then checkRangeFast_sound ch2A_vst_chk_1352 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1353 (by omega) (by omega)) else (if h : i < 138350 then checkRangeFast_sound ch2A_vst_chk_1354 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1355 (by omega) (by omega))) else (if h : i < 138685 then (if h : i < 138596 then checkRangeFast_sound ch2A_vst_chk_1356 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1357 (by omega) (by omega)) else (if h : i < 138804 then checkRangeFast_sound ch2A_vst_chk_1358 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1359 (by omega) (by omega))))
                else
                  if h : i < 139247 then
                    (if h : i < 139081 then (if h : i < 139006 then checkRangeFast_sound ch2A_vst_chk_1360 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1361 (by omega) (by omega)) else (if h : i < 139152 then checkRangeFast_sound ch2A_vst_chk_1362 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1363 (by omega) (by omega)))
                  else
                    (if h : i < 139465 then (if h : i < 139340 then checkRangeFast_sound ch2A_vst_chk_1364 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1365 (by omega) (by omega)) else (if h : i < 139699 then checkRangeFast_sound ch2A_vst_chk_1366 (by omega) (by omega) else (if h : i < 139862 then checkRangeFast_sound ch2A_vst_chk_1367 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1368 (by omega) (by omega))))
              else
                if h : i < 140958 then
                  if h : i < 140458 then
                    (if h : i < 140240 then (if h : i < 140081 then checkRangeFast_sound ch2A_vst_chk_1369 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1370 (by omega) (by omega)) else (if h : i < 140360 then checkRangeFast_sound ch2A_vst_chk_1371 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1372 (by omega) (by omega)))
                  else
                    (if h : i < 140707 then (if h : i < 140583 then checkRangeFast_sound ch2A_vst_chk_1373 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1374 (by omega) (by omega)) else (if h : i < 140790 then checkRangeFast_sound ch2A_vst_chk_1375 (by omega) (by omega) else (if h : i < 140858 then checkRangeFast_sound ch2A_vst_chk_1376 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1377 (by omega) (by omega))))
                else
                  if h : i < 141546 then
                    (if h : i < 141156 then (if h : i < 141043 then checkRangeFast_sound ch2A_vst_chk_1378 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1379 (by omega) (by omega)) else (if h : i < 141367 then checkRangeFast_sound ch2A_vst_chk_1380 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1381 (by omega) (by omega)))
                  else
                    (if h : i < 141776 then (if h : i < 141694 then checkRangeFast_sound ch2A_vst_chk_1382 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1383 (by omega) (by omega)) else (if h : i < 141879 then checkRangeFast_sound ch2A_vst_chk_1384 (by omega) (by omega) else (if h : i < 142032 then checkRangeFast_sound ch2A_vst_chk_1385 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1386 (by omega) (by omega))))
      else
        if h : i < 159080 then
          if h : i < 150633 then
            if h : i < 146201 then
              if h : i < 144112 then
                if h : i < 142898 then
                  (if h : i < 142525 then (if h : i < 142367 then (if h : i < 142231 then checkRangeFast_sound ch2A_vst_chk_1387 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1388 (by omega) (by omega)) else (if h : i < 142444 then checkRangeFast_sound ch2A_vst_chk_1389 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1390 (by omega) (by omega))) else (if h : i < 142682 then (if h : i < 142586 then checkRangeFast_sound ch2A_vst_chk_1391 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1392 (by omega) (by omega)) else (if h : i < 142772 then checkRangeFast_sound ch2A_vst_chk_1393 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1394 (by omega) (by omega))))
                else
                  if h : i < 143482 then
                    (if h : i < 143267 then (if h : i < 143101 then checkRangeFast_sound ch2A_vst_chk_1395 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1396 (by omega) (by omega)) else (if h : i < 143389 then checkRangeFast_sound ch2A_vst_chk_1397 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1398 (by omega) (by omega)))
                  else
                    (if h : i < 143762 then (if h : i < 143639 then checkRangeFast_sound ch2A_vst_chk_1399 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1400 (by omega) (by omega)) else (if h : i < 143869 then checkRangeFast_sound ch2A_vst_chk_1401 (by omega) (by omega) else (if h : i < 143983 then checkRangeFast_sound ch2A_vst_chk_1402 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1403 (by omega) (by omega))))
              else
                if h : i < 145092 then
                  (if h : i < 144477 then (if h : i < 144279 then (if h : i < 144192 then checkRangeFast_sound ch2A_vst_chk_1404 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1405 (by omega) (by omega)) else (if h : i < 144370 then checkRangeFast_sound ch2A_vst_chk_1406 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1407 (by omega) (by omega))) else (if h : i < 144857 then (if h : i < 144692 then checkRangeFast_sound ch2A_vst_chk_1408 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1409 (by omega) (by omega)) else (if h : i < 144947 then checkRangeFast_sound ch2A_vst_chk_1410 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1411 (by omega) (by omega))))
                else
                  if h : i < 145524 then
                    (if h : i < 145327 then (if h : i < 145201 then checkRangeFast_sound ch2A_vst_chk_1412 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1413 (by omega) (by omega)) else (if h : i < 145443 then checkRangeFast_sound ch2A_vst_chk_1414 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1415 (by omega) (by omega)))
                  else
                    (if h : i < 145705 then (if h : i < 145619 then checkRangeFast_sound ch2A_vst_chk_1416 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1417 (by omega) (by omega)) else (if h : i < 145805 then checkRangeFast_sound ch2A_vst_chk_1418 (by omega) (by omega) else (if h : i < 146031 then checkRangeFast_sound ch2A_vst_chk_1419 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1420 (by omega) (by omega))))
            else
              if h : i < 148371 then
                if h : i < 147092 then
                  (if h : i < 146706 then (if h : i < 146456 then (if h : i < 146311 then checkRangeFast_sound ch2A_vst_chk_1421 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1422 (by omega) (by omega)) else (if h : i < 146563 then checkRangeFast_sound ch2A_vst_chk_1423 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1424 (by omega) (by omega))) else (if h : i < 146879 then (if h : i < 146794 then checkRangeFast_sound ch2A_vst_chk_1425 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1426 (by omega) (by omega)) else (if h : i < 146972 then checkRangeFast_sound ch2A_vst_chk_1427 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1428 (by omega) (by omega))))
                else
                  if h : i < 147687 then
                    (if h : i < 147448 then (if h : i < 147329 then checkRangeFast_sound ch2A_vst_chk_1429 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1430 (by omega) (by omega)) else (if h : i < 147577 then checkRangeFast_sound ch2A_vst_chk_1431 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1432 (by omega) (by omega)))
                  else
                    (if h : i < 147899 then (if h : i < 147821 then checkRangeFast_sound ch2A_vst_chk_1433 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1434 (by omega) (by omega)) else (if h : i < 147999 then checkRangeFast_sound ch2A_vst_chk_1435 (by omega) (by omega) else (if h : i < 148135 then checkRangeFast_sound ch2A_vst_chk_1436 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1437 (by omega) (by omega))))
              else
                if h : i < 149510 then
                  if h : i < 148842 then
                    (if h : i < 148623 then (if h : i < 148507 then checkRangeFast_sound ch2A_vst_chk_1438 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1439 (by omega) (by omega)) else (if h : i < 148753 then checkRangeFast_sound ch2A_vst_chk_1440 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1441 (by omega) (by omega)))
                  else
                    (if h : i < 149152 then (if h : i < 149024 then checkRangeFast_sound ch2A_vst_chk_1442 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1443 (by omega) (by omega)) else (if h : i < 149294 then checkRangeFast_sound ch2A_vst_chk_1444 (by omega) (by omega) else (if h : i < 149421 then checkRangeFast_sound ch2A_vst_chk_1445 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1446 (by omega) (by omega))))
                else
                  if h : i < 150051 then
                    (if h : i < 149833 then (if h : i < 149688 then checkRangeFast_sound ch2A_vst_chk_1447 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1448 (by omega) (by omega)) else (if h : i < 149949 then checkRangeFast_sound ch2A_vst_chk_1449 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1450 (by omega) (by omega)))
                  else
                    (if h : i < 150303 then (if h : i < 150175 then checkRangeFast_sound ch2A_vst_chk_1451 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1452 (by omega) (by omega)) else (if h : i < 150409 then checkRangeFast_sound ch2A_vst_chk_1453 (by omega) (by omega) else (if h : i < 150505 then checkRangeFast_sound ch2A_vst_chk_1454 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1455 (by omega) (by omega))))
          else
            if h : i < 154812 then
              if h : i < 152593 then
                if h : i < 151558 then
                  (if h : i < 151099 then (if h : i < 150859 then (if h : i < 150736 then checkRangeFast_sound ch2A_vst_chk_1456 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1457 (by omega) (by omega)) else (if h : i < 150966 then checkRangeFast_sound ch2A_vst_chk_1458 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1459 (by omega) (by omega))) else (if h : i < 151375 then (if h : i < 151224 then checkRangeFast_sound ch2A_vst_chk_1460 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1461 (by omega) (by omega)) else (if h : i < 151473 then checkRangeFast_sound ch2A_vst_chk_1462 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1463 (by omega) (by omega))))
                else
                  if h : i < 151996 then
                    (if h : i < 151777 then (if h : i < 151688 then checkRangeFast_sound ch2A_vst_chk_1464 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1465 (by omega) (by omega)) else (if h : i < 151904 then checkRangeFast_sound ch2A_vst_chk_1466 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1467 (by omega) (by omega)))
                  else
                    (if h : i < 152243 then (if h : i < 152144 then checkRangeFast_sound ch2A_vst_chk_1468 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1469 (by omega) (by omega)) else (if h : i < 152345 then checkRangeFast_sound ch2A_vst_chk_1470 (by omega) (by omega) else (if h : i < 152494 then checkRangeFast_sound ch2A_vst_chk_1471 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1472 (by omega) (by omega))))
              else
                if h : i < 153821 then
                  if h : i < 153073 then
                    (if h : i < 152787 then (if h : i < 152687 then checkRangeFast_sound ch2A_vst_chk_1473 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1474 (by omega) (by omega)) else (if h : i < 152952 then checkRangeFast_sound ch2A_vst_chk_1475 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1476 (by omega) (by omega)))
                  else
                    (if h : i < 153443 then (if h : i < 153276 then checkRangeFast_sound ch2A_vst_chk_1477 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1478 (by omega) (by omega)) else (if h : i < 153567 then checkRangeFast_sound ch2A_vst_chk_1479 (by omega) (by omega) else (if h : i < 153691 then checkRangeFast_sound ch2A_vst_chk_1480 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1481 (by omega) (by omega))))
                else
                  if h : i < 154315 then
                    (if h : i < 154088 then (if h : i < 153960 then checkRangeFast_sound ch2A_vst_chk_1482 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1483 (by omega) (by omega)) else (if h : i < 154223 then checkRangeFast_sound ch2A_vst_chk_1484 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1485 (by omega) (by omega)))
                  else
                    (if h : i < 154493 then (if h : i < 154396 then checkRangeFast_sound ch2A_vst_chk_1486 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1487 (by omega) (by omega)) else (if h : i < 154611 then checkRangeFast_sound ch2A_vst_chk_1488 (by omega) (by omega) else (if h : i < 154694 then checkRangeFast_sound ch2A_vst_chk_1489 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1490 (by omega) (by omega))))
            else
              if h : i < 156860 then
                if h : i < 155725 then
                  (if h : i < 155237 then (if h : i < 155026 then (if h : i < 154887 then checkRangeFast_sound ch2A_vst_chk_1491 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1492 (by omega) (by omega)) else (if h : i < 155151 then checkRangeFast_sound ch2A_vst_chk_1493 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1494 (by omega) (by omega))) else (if h : i < 155513 then (if h : i < 155335 then checkRangeFast_sound ch2A_vst_chk_1495 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1496 (by omega) (by omega)) else (if h : i < 155617 then checkRangeFast_sound ch2A_vst_chk_1497 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1498 (by omega) (by omega))))
                else
                  if h : i < 156216 then
                    (if h : i < 155936 then (if h : i < 155810 then checkRangeFast_sound ch2A_vst_chk_1499 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1500 (by omega) (by omega)) else (if h : i < 156104 then checkRangeFast_sound ch2A_vst_chk_1501 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1502 (by omega) (by omega)))
                  else
                    (if h : i < 156421 then (if h : i < 156333 then checkRangeFast_sound ch2A_vst_chk_1503 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1504 (by omega) (by omega)) else (if h : i < 156519 then checkRangeFast_sound ch2A_vst_chk_1505 (by omega) (by omega) else (if h : i < 156705 then checkRangeFast_sound ch2A_vst_chk_1506 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1507 (by omega) (by omega))))
              else
                if h : i < 158010 then
                  if h : i < 157310 then
                    (if h : i < 157108 then (if h : i < 156993 then checkRangeFast_sound ch2A_vst_chk_1508 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1509 (by omega) (by omega)) else (if h : i < 157217 then checkRangeFast_sound ch2A_vst_chk_1510 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1511 (by omega) (by omega)))
                  else
                    (if h : i < 157644 then (if h : i < 157421 then checkRangeFast_sound ch2A_vst_chk_1512 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1513 (by omega) (by omega)) else (if h : i < 157756 then checkRangeFast_sound ch2A_vst_chk_1514 (by omega) (by omega) else (if h : i < 157888 then checkRangeFast_sound ch2A_vst_chk_1515 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1516 (by omega) (by omega))))
                else
                  if h : i < 158544 then
                    (if h : i < 158175 then (if h : i < 158087 then checkRangeFast_sound ch2A_vst_chk_1517 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1518 (by omega) (by omega)) else (if h : i < 158372 then checkRangeFast_sound ch2A_vst_chk_1519 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1520 (by omega) (by omega)))
                  else
                    (if h : i < 158776 then (if h : i < 158641 then checkRangeFast_sound ch2A_vst_chk_1521 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1522 (by omega) (by omega)) else (if h : i < 158900 then checkRangeFast_sound ch2A_vst_chk_1523 (by omega) (by omega) else (if h : i < 158990 then checkRangeFast_sound ch2A_vst_chk_1524 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1525 (by omega) (by omega))))
        else
          if h : i < 167500 then
            if h : i < 163441 then
              if h : i < 161290 then
                if h : i < 160041 then
                  (if h : i < 159654 then (if h : i < 159412 then (if h : i < 159198 then checkRangeFast_sound ch2A_vst_chk_1526 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1527 (by omega) (by omega)) else (if h : i < 159523 then checkRangeFast_sound ch2A_vst_chk_1528 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1529 (by omega) (by omega))) else (if h : i < 159874 then (if h : i < 159751 then checkRangeFast_sound ch2A_vst_chk_1530 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1531 (by omega) (by omega)) else (if h : i < 159952 then checkRangeFast_sound ch2A_vst_chk_1532 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1533 (by omega) (by omega))))
                else
                  if h : i < 160657 then
                    (if h : i < 160397 then (if h : i < 160211 then checkRangeFast_sound ch2A_vst_chk_1534 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1535 (by omega) (by omega)) else (if h : i < 160501 then checkRangeFast_sound ch2A_vst_chk_1536 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1537 (by omega) (by omega)))
                  else
                    (if h : i < 160892 then (if h : i < 160765 then checkRangeFast_sound ch2A_vst_chk_1538 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1539 (by omega) (by omega)) else (if h : i < 160979 then checkRangeFast_sound ch2A_vst_chk_1540 (by omega) (by omega) else (if h : i < 161085 then checkRangeFast_sound ch2A_vst_chk_1541 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1542 (by omega) (by omega))))
              else
                if h : i < 162260 then
                  (if h : i < 161747 then (if h : i < 161525 then (if h : i < 161402 then checkRangeFast_sound ch2A_vst_chk_1543 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1544 (by omega) (by omega)) else (if h : i < 161621 then checkRangeFast_sound ch2A_vst_chk_1545 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1546 (by omega) (by omega))) else (if h : i < 161950 then (if h : i < 161842 then checkRangeFast_sound ch2A_vst_chk_1547 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1548 (by omega) (by omega)) else (if h : i < 162148 then checkRangeFast_sound ch2A_vst_chk_1549 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1550 (by omega) (by omega))))
                else
                  if h : i < 162709 then
                    (if h : i < 162524 then (if h : i < 162394 then checkRangeFast_sound ch2A_vst_chk_1551 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1552 (by omega) (by omega)) else (if h : i < 162613 then checkRangeFast_sound ch2A_vst_chk_1553 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1554 (by omega) (by omega)))
                  else
                    (if h : i < 163050 then (if h : i < 162922 then checkRangeFast_sound ch2A_vst_chk_1555 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1556 (by omega) (by omega)) else (if h : i < 163173 then checkRangeFast_sound ch2A_vst_chk_1557 (by omega) (by omega) else (if h : i < 163270 then checkRangeFast_sound ch2A_vst_chk_1558 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1559 (by omega) (by omega))))
            else
              if h : i < 165553 then
                if h : i < 164493 then
                  (if h : i < 163964 then (if h : i < 163703 then (if h : i < 163585 then checkRangeFast_sound ch2A_vst_chk_1560 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1561 (by omega) (by omega)) else (if h : i < 163803 then checkRangeFast_sound ch2A_vst_chk_1562 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1563 (by omega) (by omega))) else (if h : i < 164200 then (if h : i < 164097 then checkRangeFast_sound ch2A_vst_chk_1564 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1565 (by omega) (by omega)) else (if h : i < 164353 then checkRangeFast_sound ch2A_vst_chk_1566 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1567 (by omega) (by omega))))
                else
                  if h : i < 164981 then
                    (if h : i < 164732 then (if h : i < 164621 then checkRangeFast_sound ch2A_vst_chk_1568 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1569 (by omega) (by omega)) else (if h : i < 164857 then checkRangeFast_sound ch2A_vst_chk_1570 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1571 (by omega) (by omega)))
                  else
                    (if h : i < 165208 then (if h : i < 165095 then checkRangeFast_sound ch2A_vst_chk_1572 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1573 (by omega) (by omega)) else (if h : i < 165347 then checkRangeFast_sound ch2A_vst_chk_1574 (by omega) (by omega) else (if h : i < 165449 then checkRangeFast_sound ch2A_vst_chk_1575 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1576 (by omega) (by omega))))
              else
                if h : i < 166481 then
                  if h : i < 165939 then
                    (if h : i < 165768 then (if h : i < 165649 then checkRangeFast_sound ch2A_vst_chk_1577 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1578 (by omega) (by omega)) else (if h : i < 165857 then checkRangeFast_sound ch2A_vst_chk_1579 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1580 (by omega) (by omega)))
                  else
                    (if h : i < 166224 then (if h : i < 166103 then checkRangeFast_sound ch2A_vst_chk_1581 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1582 (by omega) (by omega)) else (if h : i < 166335 then checkRangeFast_sound ch2A_vst_chk_1583 (by omega) (by omega) else (if h : i < 166406 then checkRangeFast_sound ch2A_vst_chk_1584 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1585 (by omega) (by omega))))
                else
                  if h : i < 166965 then
                    (if h : i < 166760 then (if h : i < 166630 then checkRangeFast_sound ch2A_vst_chk_1586 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1587 (by omega) (by omega)) else (if h : i < 166866 then checkRangeFast_sound ch2A_vst_chk_1588 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1589 (by omega) (by omega)))
                  else
                    (if h : i < 167128 then (if h : i < 167036 then checkRangeFast_sound ch2A_vst_chk_1590 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1591 (by omega) (by omega)) else (if h : i < 167291 then checkRangeFast_sound ch2A_vst_chk_1592 (by omega) (by omega) else (if h : i < 167400 then checkRangeFast_sound ch2A_vst_chk_1593 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1594 (by omega) (by omega))))
          else
            if h : i < 171786 then
              if h : i < 169519 then
                if h : i < 168370 then
                  (if h : i < 167950 then (if h : i < 167656 then (if h : i < 167573 then checkRangeFast_sound ch2A_vst_chk_1595 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1596 (by omega) (by omega)) else (if h : i < 167779 then checkRangeFast_sound ch2A_vst_chk_1597 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1598 (by omega) (by omega))) else (if h : i < 168153 then (if h : i < 168059 then checkRangeFast_sound ch2A_vst_chk_1599 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1600 (by omega) (by omega)) else (if h : i < 168230 then checkRangeFast_sound ch2A_vst_chk_1601 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1602 (by omega) (by omega))))
                else
                  if h : i < 168825 then
                    (if h : i < 168586 then (if h : i < 168489 then checkRangeFast_sound ch2A_vst_chk_1603 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1604 (by omega) (by omega)) else (if h : i < 168666 then checkRangeFast_sound ch2A_vst_chk_1605 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1606 (by omega) (by omega)))
                  else
                    (if h : i < 169131 then (if h : i < 168959 then checkRangeFast_sound ch2A_vst_chk_1607 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1608 (by omega) (by omega)) else (if h : i < 169229 then checkRangeFast_sound ch2A_vst_chk_1609 (by omega) (by omega) else (if h : i < 169365 then checkRangeFast_sound ch2A_vst_chk_1610 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1611 (by omega) (by omega))))
              else
                if h : i < 170718 then
                  if h : i < 170048 then
                    (if h : i < 169757 then (if h : i < 169651 then checkRangeFast_sound ch2A_vst_chk_1612 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1613 (by omega) (by omega)) else (if h : i < 169890 then checkRangeFast_sound ch2A_vst_chk_1614 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1615 (by omega) (by omega)))
                  else
                    (if h : i < 170346 then (if h : i < 170201 then checkRangeFast_sound ch2A_vst_chk_1616 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1617 (by omega) (by omega)) else (if h : i < 170458 then checkRangeFast_sound ch2A_vst_chk_1618 (by omega) (by omega) else (if h : i < 170591 then checkRangeFast_sound ch2A_vst_chk_1619 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1620 (by omega) (by omega))))
                else
                  if h : i < 171260 then
                    (if h : i < 170992 then (if h : i < 170835 then checkRangeFast_sound ch2A_vst_chk_1621 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1622 (by omega) (by omega)) else (if h : i < 171162 then checkRangeFast_sound ch2A_vst_chk_1623 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1624 (by omega) (by omega)))
                  else
                    (if h : i < 171491 then (if h : i < 171395 then checkRangeFast_sound ch2A_vst_chk_1625 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1626 (by omega) (by omega)) else (if h : i < 171616 then checkRangeFast_sound ch2A_vst_chk_1627 (by omega) (by omega) else (if h : i < 171711 then checkRangeFast_sound ch2A_vst_chk_1628 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1629 (by omega) (by omega))))
            else
              if h : i < 173556 then
                if h : i < 172632 then
                  (if h : i < 172198 then (if h : i < 171988 then (if h : i < 171896 then checkRangeFast_sound ch2A_vst_chk_1630 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1631 (by omega) (by omega)) else (if h : i < 172067 then checkRangeFast_sound ch2A_vst_chk_1632 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1633 (by omega) (by omega))) else (if h : i < 172371 then (if h : i < 172299 then checkRangeFast_sound ch2A_vst_chk_1634 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1635 (by omega) (by omega)) else (if h : i < 172529 then checkRangeFast_sound ch2A_vst_chk_1636 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1637 (by omega) (by omega))))
                else
                  if h : i < 173043 then
                    (if h : i < 172795 then (if h : i < 172720 then checkRangeFast_sound ch2A_vst_chk_1638 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1639 (by omega) (by omega)) else (if h : i < 172932 then checkRangeFast_sound ch2A_vst_chk_1640 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1641 (by omega) (by omega)))
                  else
                    (if h : i < 173220 then (if h : i < 173145 then checkRangeFast_sound ch2A_vst_chk_1642 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1643 (by omega) (by omega)) else (if h : i < 173325 then checkRangeFast_sound ch2A_vst_chk_1644 (by omega) (by omega) else (if h : i < 173456 then checkRangeFast_sound ch2A_vst_chk_1645 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1646 (by omega) (by omega))))
              else
                if h : i < 174498 then
                  if h : i < 173962 then
                    (if h : i < 173728 then (if h : i < 173644 then checkRangeFast_sound ch2A_vst_chk_1647 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1648 (by omega) (by omega)) else (if h : i < 173819 then checkRangeFast_sound ch2A_vst_chk_1649 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1650 (by omega) (by omega)))
                  else
                    (if h : i < 174164 then (if h : i < 174069 then checkRangeFast_sound ch2A_vst_chk_1651 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1652 (by omega) (by omega)) else (if h : i < 174243 then checkRangeFast_sound ch2A_vst_chk_1653 (by omega) (by omega) else (if h : i < 174398 then checkRangeFast_sound ch2A_vst_chk_1654 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1655 (by omega) (by omega))))
                else
                  if h : i < 175114 then
                    (if h : i < 174822 then (if h : i < 174596 then checkRangeFast_sound ch2A_vst_chk_1656 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1657 (by omega) (by omega)) else (if h : i < 174985 then checkRangeFast_sound ch2A_vst_chk_1658 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1659 (by omega) (by omega)))
                  else
                    (if h : i < 175380 then (if h : i < 175253 then checkRangeFast_sound ch2A_vst_chk_1660 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1661 (by omega) (by omega)) else (if h : i < 175541 then checkRangeFast_sound ch2A_vst_chk_1662 (by omega) (by omega) else (if h : i < 175656 then checkRangeFast_sound ch2A_vst_chk_1663 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1664 (by omega) (by omega))))

private theorem ch2A_vst_all_3 : ∀ i, 175759 ≤ i → i < 243226 → (checkVStepAt ch2A_Ns ch2A_Nrcp ch2A_vecs ch2A_stepTbl ch2A_vStep) i = true := fun i hlo hi =>
      if h : i < 207501 then
        if h : i < 190766 then
          if h : i < 183127 then
            if h : i < 179239 then
              if h : i < 177697 then
                if h : i < 176633 then
                  (if h : i < 176194 then (if h : i < 175973 then (if h : i < 175871 then checkRangeFast_sound ch2A_vst_chk_1665 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1666 (by omega) (by omega)) else (if h : i < 176092 then checkRangeFast_sound ch2A_vst_chk_1667 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1668 (by omega) (by omega))) else (if h : i < 176433 then (if h : i < 176288 then checkRangeFast_sound ch2A_vst_chk_1669 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1670 (by omega) (by omega)) else (if h : i < 176541 then checkRangeFast_sound ch2A_vst_chk_1671 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1672 (by omega) (by omega))))
                else
                  if h : i < 177119 then
                    (if h : i < 176885 then (if h : i < 176779 then checkRangeFast_sound ch2A_vst_chk_1673 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1674 (by omega) (by omega)) else (if h : i < 177011 then checkRangeFast_sound ch2A_vst_chk_1675 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1676 (by omega) (by omega)))
                  else
                    (if h : i < 177342 then (if h : i < 177230 then checkRangeFast_sound ch2A_vst_chk_1677 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1678 (by omega) (by omega)) else (if h : i < 177485 then checkRangeFast_sound ch2A_vst_chk_1679 (by omega) (by omega) else (if h : i < 177613 then checkRangeFast_sound ch2A_vst_chk_1680 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1681 (by omega) (by omega))))
              else
                if h : i < 178428 then
                  (if h : i < 178054 then (if h : i < 177867 then (if h : i < 177769 then checkRangeFast_sound ch2A_vst_chk_1682 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1683 (by omega) (by omega)) else (if h : i < 177943 then checkRangeFast_sound ch2A_vst_chk_1684 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1685 (by omega) (by omega))) else (if h : i < 178220 then (if h : i < 178147 then checkRangeFast_sound ch2A_vst_chk_1686 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1687 (by omega) (by omega)) else (if h : i < 178295 then checkRangeFast_sound ch2A_vst_chk_1688 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1689 (by omega) (by omega))))
                else
                  if h : i < 178748 then
                    (if h : i < 178605 then (if h : i < 178510 then checkRangeFast_sound ch2A_vst_chk_1690 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1691 (by omega) (by omega)) else (if h : i < 178667 then checkRangeFast_sound ch2A_vst_chk_1692 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1693 (by omega) (by omega)))
                  else
                    (if h : i < 179004 then (if h : i < 178899 then checkRangeFast_sound ch2A_vst_chk_1694 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1695 (by omega) (by omega)) else (if h : i < 179091 then checkRangeFast_sound ch2A_vst_chk_1696 (by omega) (by omega) else (if h : i < 179174 then checkRangeFast_sound ch2A_vst_chk_1697 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1698 (by omega) (by omega))))
            else
              if h : i < 181190 then
                if h : i < 180096 then
                  (if h : i < 179706 then (if h : i < 179496 then (if h : i < 179390 then checkRangeFast_sound ch2A_vst_chk_1699 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1700 (by omega) (by omega)) else (if h : i < 179609 then checkRangeFast_sound ch2A_vst_chk_1701 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1702 (by omega) (by omega))) else (if h : i < 179860 then (if h : i < 179778 then checkRangeFast_sound ch2A_vst_chk_1703 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1704 (by omega) (by omega)) else (if h : i < 180011 then checkRangeFast_sound ch2A_vst_chk_1705 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1706 (by omega) (by omega))))
                else
                  if h : i < 180466 then
                    (if h : i < 180311 then (if h : i < 180215 then checkRangeFast_sound ch2A_vst_chk_1707 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1708 (by omega) (by omega)) else (if h : i < 180390 then checkRangeFast_sound ch2A_vst_chk_1709 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1710 (by omega) (by omega)))
                  else
                    (if h : i < 180729 then (if h : i < 180623 then checkRangeFast_sound ch2A_vst_chk_1711 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1712 (by omega) (by omega)) else (if h : i < 180842 then checkRangeFast_sound ch2A_vst_chk_1713 (by omega) (by omega) else (if h : i < 181020 then checkRangeFast_sound ch2A_vst_chk_1714 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1715 (by omega) (by omega))))
              else
                if h : i < 182358 then
                  if h : i < 181721 then
                    (if h : i < 181457 then (if h : i < 181319 then checkRangeFast_sound ch2A_vst_chk_1716 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1717 (by omega) (by omega)) else (if h : i < 181585 then checkRangeFast_sound ch2A_vst_chk_1718 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1719 (by omega) (by omega)))
                  else
                    (if h : i < 181972 then (if h : i < 181844 then checkRangeFast_sound ch2A_vst_chk_1720 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1721 (by omega) (by omega)) else (if h : i < 182127 then checkRangeFast_sound ch2A_vst_chk_1722 (by omega) (by omega) else (if h : i < 182242 then checkRangeFast_sound ch2A_vst_chk_1723 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1724 (by omega) (by omega))))
                else
                  if h : i < 182716 then
                    (if h : i < 182540 then (if h : i < 182436 then checkRangeFast_sound ch2A_vst_chk_1725 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1726 (by omega) (by omega)) else (if h : i < 182607 then checkRangeFast_sound ch2A_vst_chk_1727 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1728 (by omega) (by omega)))
                  else
                    (if h : i < 182856 then (if h : i < 182803 then checkRangeFast_sound ch2A_vst_chk_1729 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1730 (by omega) (by omega)) else (if h : i < 182967 then checkRangeFast_sound ch2A_vst_chk_1731 (by omega) (by omega) else (if h : i < 183054 then checkRangeFast_sound ch2A_vst_chk_1732 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1733 (by omega) (by omega))))
          else
            if h : i < 186800 then
              if h : i < 184613 then
                if h : i < 183805 then
                  (if h : i < 183488 then (if h : i < 183319 then (if h : i < 183198 then checkRangeFast_sound ch2A_vst_chk_1734 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1735 (by omega) (by omega)) else (if h : i < 183403 then checkRangeFast_sound ch2A_vst_chk_1736 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1737 (by omega) (by omega))) else (if h : i < 183619 then (if h : i < 183542 then checkRangeFast_sound ch2A_vst_chk_1738 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1739 (by omega) (by omega)) else (if h : i < 183732 then checkRangeFast_sound ch2A_vst_chk_1740 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1741 (by omega) (by omega))))
                else
                  if h : i < 184185 then
                    (if h : i < 183955 then (if h : i < 183892 then checkRangeFast_sound ch2A_vst_chk_1742 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1743 (by omega) (by omega)) else (if h : i < 184088 then checkRangeFast_sound ch2A_vst_chk_1744 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1745 (by omega) (by omega)))
                  else
                    (if h : i < 184341 then (if h : i < 184269 then checkRangeFast_sound ch2A_vst_chk_1746 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1747 (by omega) (by omega)) else (if h : i < 184455 then checkRangeFast_sound ch2A_vst_chk_1748 (by omega) (by omega) else (if h : i < 184541 then checkRangeFast_sound ch2A_vst_chk_1749 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1750 (by omega) (by omega))))
              else
                if h : i < 185756 then
                  if h : i < 185222 then
                    (if h : i < 184985 then (if h : i < 184732 then checkRangeFast_sound ch2A_vst_chk_1751 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1752 (by omega) (by omega)) else (if h : i < 185103 then checkRangeFast_sound ch2A_vst_chk_1753 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1754 (by omega) (by omega)))
                  else
                    (if h : i < 185427 then (if h : i < 185329 then checkRangeFast_sound ch2A_vst_chk_1755 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1756 (by omega) (by omega)) else (if h : i < 185578 then checkRangeFast_sound ch2A_vst_chk_1757 (by omega) (by omega) else (if h : i < 185675 then checkRangeFast_sound ch2A_vst_chk_1758 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1759 (by omega) (by omega))))
                else
                  if h : i < 186238 then
                    (if h : i < 186042 then (if h : i < 185920 then checkRangeFast_sound ch2A_vst_chk_1760 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1761 (by omega) (by omega)) else (if h : i < 186163 then checkRangeFast_sound ch2A_vst_chk_1762 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1763 (by omega) (by omega)))
                  else
                    (if h : i < 186497 then (if h : i < 186331 then checkRangeFast_sound ch2A_vst_chk_1764 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1765 (by omega) (by omega)) else (if h : i < 186613 then checkRangeFast_sound ch2A_vst_chk_1766 (by omega) (by omega) else (if h : i < 186718 then checkRangeFast_sound ch2A_vst_chk_1767 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1768 (by omega) (by omega))))
            else
              if h : i < 188914 then
                if h : i < 187752 then
                  (if h : i < 187275 then (if h : i < 187061 then (if h : i < 186896 then checkRangeFast_sound ch2A_vst_chk_1769 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1770 (by omega) (by omega)) else (if h : i < 187179 then checkRangeFast_sound ch2A_vst_chk_1771 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1772 (by omega) (by omega))) else (if h : i < 187531 then (if h : i < 187354 then checkRangeFast_sound ch2A_vst_chk_1773 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1774 (by omega) (by omega)) else (if h : i < 187654 then checkRangeFast_sound ch2A_vst_chk_1775 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1776 (by omega) (by omega))))
                else
                  if h : i < 188245 then
                    (if h : i < 188000 then (if h : i < 187843 then checkRangeFast_sound ch2A_vst_chk_1777 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1778 (by omega) (by omega)) else (if h : i < 188112 then checkRangeFast_sound ch2A_vst_chk_1779 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1780 (by omega) (by omega)))
                  else
                    (if h : i < 188640 then (if h : i < 188545 then checkRangeFast_sound ch2A_vst_chk_1781 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1782 (by omega) (by omega)) else (if h : i < 188740 then checkRangeFast_sound ch2A_vst_chk_1783 (by omega) (by omega) else (if h : i < 188831 then checkRangeFast_sound ch2A_vst_chk_1784 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1785 (by omega) (by omega))))
              else
                if h : i < 189742 then
                  if h : i < 189281 then
                    (if h : i < 189099 then (if h : i < 188990 then checkRangeFast_sound ch2A_vst_chk_1786 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1787 (by omega) (by omega)) else (if h : i < 189177 then checkRangeFast_sound ch2A_vst_chk_1788 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1789 (by omega) (by omega)))
                  else
                    (if h : i < 189443 then (if h : i < 189365 then checkRangeFast_sound ch2A_vst_chk_1790 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1791 (by omega) (by omega)) else (if h : i < 189560 then checkRangeFast_sound ch2A_vst_chk_1792 (by omega) (by omega) else (if h : i < 189651 then checkRangeFast_sound ch2A_vst_chk_1793 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1794 (by omega) (by omega))))
                else
                  if h : i < 190289 then
                    (if h : i < 189948 then (if h : i < 189858 then checkRangeFast_sound ch2A_vst_chk_1795 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1796 (by omega) (by omega)) else (if h : i < 190072 then checkRangeFast_sound ch2A_vst_chk_1797 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1798 (by omega) (by omega)))
                  else
                    (if h : i < 190472 then (if h : i < 190389 then checkRangeFast_sound ch2A_vst_chk_1799 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1800 (by omega) (by omega)) else (if h : i < 190585 then checkRangeFast_sound ch2A_vst_chk_1801 (by omega) (by omega) else (if h : i < 190674 then checkRangeFast_sound ch2A_vst_chk_1802 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1803 (by omega) (by omega))))
        else
          if h : i < 199014 then
            if h : i < 194550 then
              if h : i < 192790 then
                if h : i < 191639 then
                  (if h : i < 191174 then (if h : i < 190962 then (if h : i < 190894 then checkRangeFast_sound ch2A_vst_chk_1804 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1805 (by omega) (by omega)) else (if h : i < 191082 then checkRangeFast_sound ch2A_vst_chk_1806 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1807 (by omega) (by omega))) else (if h : i < 191412 then (if h : i < 191262 then checkRangeFast_sound ch2A_vst_chk_1808 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1809 (by omega) (by omega)) else (if h : i < 191514 then checkRangeFast_sound ch2A_vst_chk_1810 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1811 (by omega) (by omega))))
                else
                  if h : i < 192255 then
                    (if h : i < 191864 then (if h : i < 191771 then checkRangeFast_sound ch2A_vst_chk_1812 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1813 (by omega) (by omega)) else (if h : i < 192000 then checkRangeFast_sound ch2A_vst_chk_1814 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1815 (by omega) (by omega)))
                  else
                    (if h : i < 192452 then (if h : i < 192363 then checkRangeFast_sound ch2A_vst_chk_1816 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1817 (by omega) (by omega)) else (if h : i < 192581 then checkRangeFast_sound ch2A_vst_chk_1818 (by omega) (by omega) else (if h : i < 192659 then checkRangeFast_sound ch2A_vst_chk_1819 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1820 (by omega) (by omega))))
              else
                if h : i < 193650 then
                  (if h : i < 193250 then (if h : i < 192979 then (if h : i < 192904 then checkRangeFast_sound ch2A_vst_chk_1821 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1822 (by omega) (by omega)) else (if h : i < 193135 then checkRangeFast_sound ch2A_vst_chk_1823 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1824 (by omega) (by omega))) else (if h : i < 193416 then (if h : i < 193339 then checkRangeFast_sound ch2A_vst_chk_1825 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1826 (by omega) (by omega)) else (if h : i < 193489 then checkRangeFast_sound ch2A_vst_chk_1827 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1828 (by omega) (by omega))))
                else
                  if h : i < 194026 then
                    (if h : i < 193855 then (if h : i < 193759 then checkRangeFast_sound ch2A_vst_chk_1829 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1830 (by omega) (by omega)) else (if h : i < 193931 then checkRangeFast_sound ch2A_vst_chk_1831 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1832 (by omega) (by omega)))
                  else
                    (if h : i < 194291 then (if h : i < 194184 then checkRangeFast_sound ch2A_vst_chk_1833 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1834 (by omega) (by omega)) else (if h : i < 194382 then checkRangeFast_sound ch2A_vst_chk_1835 (by omega) (by omega) else (if h : i < 194475 then checkRangeFast_sound ch2A_vst_chk_1836 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1837 (by omega) (by omega))))
            else
              if h : i < 196830 then
                if h : i < 195499 then
                  (if h : i < 195038 then (if h : i < 194847 then (if h : i < 194725 then checkRangeFast_sound ch2A_vst_chk_1838 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1839 (by omega) (by omega)) else (if h : i < 194950 then checkRangeFast_sound ch2A_vst_chk_1840 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1841 (by omega) (by omega))) else (if h : i < 195306 then (if h : i < 195177 then checkRangeFast_sound ch2A_vst_chk_1842 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1843 (by omega) (by omega)) else (if h : i < 195396 then checkRangeFast_sound ch2A_vst_chk_1844 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1845 (by omega) (by omega))))
                else
                  if h : i < 196221 then
                    (if h : i < 195970 then (if h : i < 195661 then checkRangeFast_sound ch2A_vst_chk_1846 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1847 (by omega) (by omega)) else (if h : i < 196101 then checkRangeFast_sound ch2A_vst_chk_1848 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1849 (by omega) (by omega)))
                  else
                    (if h : i < 196452 then (if h : i < 196335 then checkRangeFast_sound ch2A_vst_chk_1850 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1851 (by omega) (by omega)) else (if h : i < 196576 then checkRangeFast_sound ch2A_vst_chk_1852 (by omega) (by omega) else (if h : i < 196686 then checkRangeFast_sound ch2A_vst_chk_1853 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1854 (by omega) (by omega))))
              else
                if h : i < 197963 then
                  if h : i < 197366 then
                    (if h : i < 197072 then (if h : i < 196947 then checkRangeFast_sound ch2A_vst_chk_1855 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1856 (by omega) (by omega)) else (if h : i < 197254 then checkRangeFast_sound ch2A_vst_chk_1857 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1858 (by omega) (by omega)))
                  else
                    (if h : i < 197634 then (if h : i < 197478 then checkRangeFast_sound ch2A_vst_chk_1859 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1860 (by omega) (by omega)) else (if h : i < 197717 then checkRangeFast_sound ch2A_vst_chk_1861 (by omega) (by omega) else (if h : i < 197857 then checkRangeFast_sound ch2A_vst_chk_1862 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1863 (by omega) (by omega))))
                else
                  if h : i < 198438 then
                    (if h : i < 198156 then (if h : i < 198054 then checkRangeFast_sound ch2A_vst_chk_1864 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1865 (by omega) (by omega)) else (if h : i < 198317 then checkRangeFast_sound ch2A_vst_chk_1866 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1867 (by omega) (by omega)))
                  else
                    (if h : i < 198703 then (if h : i < 198526 then checkRangeFast_sound ch2A_vst_chk_1868 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1869 (by omega) (by omega)) else (if h : i < 198812 then checkRangeFast_sound ch2A_vst_chk_1870 (by omega) (by omega) else (if h : i < 198918 then checkRangeFast_sound ch2A_vst_chk_1871 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1872 (by omega) (by omega))))
          else
            if h : i < 203317 then
              if h : i < 201202 then
                if h : i < 200067 then
                  (if h : i < 199533 then (if h : i < 199271 then (if h : i < 199158 then checkRangeFast_sound ch2A_vst_chk_1873 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1874 (by omega) (by omega)) else (if h : i < 199421 then checkRangeFast_sound ch2A_vst_chk_1875 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1876 (by omega) (by omega))) else (if h : i < 199789 then (if h : i < 199675 then checkRangeFast_sound ch2A_vst_chk_1877 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1878 (by omega) (by omega)) else (if h : i < 199930 then checkRangeFast_sound ch2A_vst_chk_1879 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1880 (by omega) (by omega))))
                else
                  if h : i < 200597 then
                    (if h : i < 200366 then (if h : i < 200243 then checkRangeFast_sound ch2A_vst_chk_1881 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1882 (by omega) (by omega)) else (if h : i < 200496 then checkRangeFast_sound ch2A_vst_chk_1883 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1884 (by omega) (by omega)))
                  else
                    (if h : i < 200815 then (if h : i < 200720 then checkRangeFast_sound ch2A_vst_chk_1885 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1886 (by omega) (by omega)) else (if h : i < 200973 then checkRangeFast_sound ch2A_vst_chk_1887 (by omega) (by omega) else (if h : i < 201075 then checkRangeFast_sound ch2A_vst_chk_1888 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1889 (by omega) (by omega))))
              else
                if h : i < 202286 then
                  if h : i < 201729 then
                    (if h : i < 201440 then (if h : i < 201315 then checkRangeFast_sound ch2A_vst_chk_1890 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1891 (by omega) (by omega)) else (if h : i < 201571 then checkRangeFast_sound ch2A_vst_chk_1892 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1893 (by omega) (by omega)))
                  else
                    (if h : i < 201973 then (if h : i < 201884 then checkRangeFast_sound ch2A_vst_chk_1894 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1895 (by omega) (by omega)) else (if h : i < 202066 then checkRangeFast_sound ch2A_vst_chk_1896 (by omega) (by omega) else (if h : i < 202154 then checkRangeFast_sound ch2A_vst_chk_1897 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1898 (by omega) (by omega))))
                else
                  if h : i < 202715 then
                    (if h : i < 202502 then (if h : i < 202371 then checkRangeFast_sound ch2A_vst_chk_1899 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1900 (by omega) (by omega)) else (if h : i < 202589 then checkRangeFast_sound ch2A_vst_chk_1901 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1902 (by omega) (by omega)))
                  else
                    (if h : i < 202941 then (if h : i < 202803 then checkRangeFast_sound ch2A_vst_chk_1903 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1904 (by omega) (by omega)) else (if h : i < 203055 then checkRangeFast_sound ch2A_vst_chk_1905 (by omega) (by omega) else (if h : i < 203200 then checkRangeFast_sound ch2A_vst_chk_1906 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1907 (by omega) (by omega))))
            else
              if h : i < 205311 then
                if h : i < 204230 then
                  (if h : i < 203767 then (if h : i < 203553 then (if h : i < 203423 then checkRangeFast_sound ch2A_vst_chk_1908 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1909 (by omega) (by omega)) else (if h : i < 203666 then checkRangeFast_sound ch2A_vst_chk_1910 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1911 (by omega) (by omega))) else (if h : i < 204009 then (if h : i < 203910 then checkRangeFast_sound ch2A_vst_chk_1912 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1913 (by omega) (by omega)) else (if h : i < 204138 then checkRangeFast_sound ch2A_vst_chk_1914 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1915 (by omega) (by omega))))
                else
                  if h : i < 204760 then
                    (if h : i < 204510 then (if h : i < 204383 then checkRangeFast_sound ch2A_vst_chk_1916 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1917 (by omega) (by omega)) else (if h : i < 204647 then checkRangeFast_sound ch2A_vst_chk_1918 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1919 (by omega) (by omega)))
                  else
                    (if h : i < 204969 then (if h : i < 204879 then checkRangeFast_sound ch2A_vst_chk_1920 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1921 (by omega) (by omega)) else (if h : i < 205117 then checkRangeFast_sound ch2A_vst_chk_1922 (by omega) (by omega) else (if h : i < 205228 then checkRangeFast_sound ch2A_vst_chk_1923 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1924 (by omega) (by omega))))
              else
                if h : i < 206372 then
                  if h : i < 205788 then
                    (if h : i < 205599 then (if h : i < 205461 then checkRangeFast_sound ch2A_vst_chk_1925 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1926 (by omega) (by omega)) else (if h : i < 205704 then checkRangeFast_sound ch2A_vst_chk_1927 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1928 (by omega) (by omega)))
                  else
                    (if h : i < 206091 then (if h : i < 205962 then checkRangeFast_sound ch2A_vst_chk_1929 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1930 (by omega) (by omega)) else (if h : i < 206201 then checkRangeFast_sound ch2A_vst_chk_1931 (by omega) (by omega) else (if h : i < 206277 then checkRangeFast_sound ch2A_vst_chk_1932 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1933 (by omega) (by omega))))
                else
                  if h : i < 206858 then
                    (if h : i < 206666 then (if h : i < 206554 then checkRangeFast_sound ch2A_vst_chk_1934 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1935 (by omega) (by omega)) else (if h : i < 206776 then checkRangeFast_sound ch2A_vst_chk_1936 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1937 (by omega) (by omega)))
                  else
                    (if h : i < 207152 then (if h : i < 207003 then checkRangeFast_sound ch2A_vst_chk_1938 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1939 (by omega) (by omega)) else (if h : i < 207269 then checkRangeFast_sound ch2A_vst_chk_1940 (by omega) (by omega) else (if h : i < 207368 then checkRangeFast_sound ch2A_vst_chk_1941 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1942 (by omega) (by omega))))
      else
        if h : i < 225174 then
          if h : i < 216083 then
            if h : i < 211812 then
              if h : i < 209725 then
                if h : i < 208588 then
                  (if h : i < 208089 then (if h : i < 207796 then (if h : i < 207654 then checkRangeFast_sound ch2A_vst_chk_1943 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1944 (by omega) (by omega)) else (if h : i < 207972 then checkRangeFast_sound ch2A_vst_chk_1945 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1946 (by omega) (by omega))) else (if h : i < 208352 then (if h : i < 208228 then checkRangeFast_sound ch2A_vst_chk_1947 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1948 (by omega) (by omega)) else (if h : i < 208473 then checkRangeFast_sound ch2A_vst_chk_1949 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1950 (by omega) (by omega))))
                else
                  if h : i < 209089 then
                    (if h : i < 208835 then (if h : i < 208718 then checkRangeFast_sound ch2A_vst_chk_1951 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1952 (by omega) (by omega)) else (if h : i < 208957 then checkRangeFast_sound ch2A_vst_chk_1953 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1954 (by omega) (by omega)))
                  else
                    (if h : i < 209348 then (if h : i < 209203 then checkRangeFast_sound ch2A_vst_chk_1955 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1956 (by omega) (by omega)) else (if h : i < 209489 then checkRangeFast_sound ch2A_vst_chk_1957 (by omega) (by omega) else (if h : i < 209591 then checkRangeFast_sound ch2A_vst_chk_1958 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1959 (by omega) (by omega))))
              else
                if h : i < 210684 then
                  (if h : i < 210211 then (if h : i < 209963 then (if h : i < 209819 then checkRangeFast_sound ch2A_vst_chk_1960 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1961 (by omega) (by omega)) else (if h : i < 210055 then checkRangeFast_sound ch2A_vst_chk_1962 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1963 (by omega) (by omega))) else (if h : i < 210397 then (if h : i < 210320 then checkRangeFast_sound ch2A_vst_chk_1964 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1965 (by omega) (by omega)) else (if h : i < 210564 then checkRangeFast_sound ch2A_vst_chk_1966 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1967 (by omega) (by omega))))
                else
                  if h : i < 211163 then
                    (if h : i < 210944 then (if h : i < 210775 then checkRangeFast_sound ch2A_vst_chk_1968 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1969 (by omega) (by omega)) else (if h : i < 211058 then checkRangeFast_sound ch2A_vst_chk_1970 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1971 (by omega) (by omega)))
                  else
                    (if h : i < 211477 then (if h : i < 211299 then checkRangeFast_sound ch2A_vst_chk_1972 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1973 (by omega) (by omega)) else (if h : i < 211587 then checkRangeFast_sound ch2A_vst_chk_1974 (by omega) (by omega) else (if h : i < 211710 then checkRangeFast_sound ch2A_vst_chk_1975 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1976 (by omega) (by omega))))
            else
              if h : i < 213865 then
                if h : i < 212788 then
                  (if h : i < 212312 then (if h : i < 212061 then (if h : i < 211964 then checkRangeFast_sound ch2A_vst_chk_1977 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1978 (by omega) (by omega)) else (if h : i < 212213 then checkRangeFast_sound ch2A_vst_chk_1979 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1980 (by omega) (by omega))) else (if h : i < 212561 then (if h : i < 212439 then checkRangeFast_sound ch2A_vst_chk_1981 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1982 (by omega) (by omega)) else (if h : i < 212651 then checkRangeFast_sound ch2A_vst_chk_1983 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1984 (by omega) (by omega))))
                else
                  if h : i < 213286 then
                    (if h : i < 213077 then (if h : i < 212901 then checkRangeFast_sound ch2A_vst_chk_1985 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1986 (by omega) (by omega)) else (if h : i < 213175 then checkRangeFast_sound ch2A_vst_chk_1987 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1988 (by omega) (by omega)))
                  else
                    (if h : i < 213512 then (if h : i < 213415 then checkRangeFast_sound ch2A_vst_chk_1989 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1990 (by omega) (by omega)) else (if h : i < 213657 then checkRangeFast_sound ch2A_vst_chk_1991 (by omega) (by omega) else (if h : i < 213774 then checkRangeFast_sound ch2A_vst_chk_1992 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1993 (by omega) (by omega))))
              else
                if h : i < 214961 then
                  if h : i < 214348 then
                    (if h : i < 214110 then (if h : i < 214019 then checkRangeFast_sound ch2A_vst_chk_1994 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1995 (by omega) (by omega)) else (if h : i < 214221 then checkRangeFast_sound ch2A_vst_chk_1996 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1997 (by omega) (by omega)))
                  else
                    (if h : i < 214565 then (if h : i < 214432 then checkRangeFast_sound ch2A_vst_chk_1998 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_1999 (by omega) (by omega)) else (if h : i < 214684 then checkRangeFast_sound ch2A_vst_chk_2000 (by omega) (by omega) else (if h : i < 214803 then checkRangeFast_sound ch2A_vst_chk_2001 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2002 (by omega) (by omega))))
                else
                  if h : i < 215430 then
                    (if h : i < 215186 then (if h : i < 215086 then checkRangeFast_sound ch2A_vst_chk_2003 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2004 (by omega) (by omega)) else (if h : i < 215323 then checkRangeFast_sound ch2A_vst_chk_2005 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2006 (by omega) (by omega)))
                  else
                    (if h : i < 215715 then (if h : i < 215591 then checkRangeFast_sound ch2A_vst_chk_2007 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2008 (by omega) (by omega)) else (if h : i < 215842 then checkRangeFast_sound ch2A_vst_chk_2009 (by omega) (by omega) else (if h : i < 215978 then checkRangeFast_sound ch2A_vst_chk_2010 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2011 (by omega) (by omega))))
          else
            if h : i < 220567 then
              if h : i < 218246 then
                if h : i < 217151 then
                  (if h : i < 216534 then (if h : i < 216329 then (if h : i < 216173 then checkRangeFast_sound ch2A_vst_chk_2012 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2013 (by omega) (by omega)) else (if h : i < 216443 then checkRangeFast_sound ch2A_vst_chk_2014 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2015 (by omega) (by omega))) else (if h : i < 216780 then (if h : i < 216676 then checkRangeFast_sound ch2A_vst_chk_2016 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2017 (by omega) (by omega)) else (if h : i < 216932 then checkRangeFast_sound ch2A_vst_chk_2018 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2019 (by omega) (by omega))))
                else
                  if h : i < 217657 then
                    (if h : i < 217401 then (if h : i < 217272 then checkRangeFast_sound ch2A_vst_chk_2020 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2021 (by omega) (by omega)) else (if h : i < 217503 then checkRangeFast_sound ch2A_vst_chk_2022 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2023 (by omega) (by omega)))
                  else
                    (if h : i < 217879 then (if h : i < 217778 then checkRangeFast_sound ch2A_vst_chk_2024 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2025 (by omega) (by omega)) else (if h : i < 218002 then checkRangeFast_sound ch2A_vst_chk_2026 (by omega) (by omega) else (if h : i < 218131 then checkRangeFast_sound ch2A_vst_chk_2027 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2028 (by omega) (by omega))))
              else
                if h : i < 219373 then
                  if h : i < 218764 then
                    (if h : i < 218510 then (if h : i < 218371 then checkRangeFast_sound ch2A_vst_chk_2029 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2030 (by omega) (by omega)) else (if h : i < 218608 then checkRangeFast_sound ch2A_vst_chk_2031 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2032 (by omega) (by omega)))
                  else
                    (if h : i < 218971 then (if h : i < 218877 then checkRangeFast_sound ch2A_vst_chk_2033 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2034 (by omega) (by omega)) else (if h : i < 219136 then checkRangeFast_sound ch2A_vst_chk_2035 (by omega) (by omega) else (if h : i < 219260 then checkRangeFast_sound ch2A_vst_chk_2036 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2037 (by omega) (by omega))))
                else
                  if h : i < 219924 then
                    (if h : i < 219668 then (if h : i < 219536 then checkRangeFast_sound ch2A_vst_chk_2038 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2039 (by omega) (by omega)) else (if h : i < 219795 then checkRangeFast_sound ch2A_vst_chk_2040 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2041 (by omega) (by omega)))
                  else
                    (if h : i < 220148 then (if h : i < 220022 then checkRangeFast_sound ch2A_vst_chk_2042 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2043 (by omega) (by omega)) else (if h : i < 220309 then checkRangeFast_sound ch2A_vst_chk_2044 (by omega) (by omega) else (if h : i < 220423 then checkRangeFast_sound ch2A_vst_chk_2045 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2046 (by omega) (by omega))))
            else
              if h : i < 222828 then
                if h : i < 221607 then
                  (if h : i < 221104 then (if h : i < 220824 then (if h : i < 220706 then checkRangeFast_sound ch2A_vst_chk_2047 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2048 (by omega) (by omega)) else (if h : i < 220978 then checkRangeFast_sound ch2A_vst_chk_2049 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2050 (by omega) (by omega))) else (if h : i < 221362 then (if h : i < 221198 then checkRangeFast_sound ch2A_vst_chk_2051 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2052 (by omega) (by omega)) else (if h : i < 221491 then checkRangeFast_sound ch2A_vst_chk_2053 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2054 (by omega) (by omega))))
                else
                  if h : i < 222151 then
                    (if h : i < 221858 then (if h : i < 221710 then checkRangeFast_sound ch2A_vst_chk_2055 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2056 (by omega) (by omega)) else (if h : i < 221997 then checkRangeFast_sound ch2A_vst_chk_2057 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2058 (by omega) (by omega)))
                  else
                    (if h : i < 222477 then (if h : i < 222363 then checkRangeFast_sound ch2A_vst_chk_2059 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2060 (by omega) (by omega)) else (if h : i < 222594 then checkRangeFast_sound ch2A_vst_chk_2061 (by omega) (by omega) else (if h : i < 222721 then checkRangeFast_sound ch2A_vst_chk_2062 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2063 (by omega) (by omega))))
              else
                if h : i < 224040 then
                  if h : i < 223328 then
                    (if h : i < 223066 then (if h : i < 222975 then checkRangeFast_sound ch2A_vst_chk_2064 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2065 (by omega) (by omega)) else (if h : i < 223223 then checkRangeFast_sound ch2A_vst_chk_2066 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2067 (by omega) (by omega)))
                  else
                    (if h : i < 223574 then (if h : i < 223461 then checkRangeFast_sound ch2A_vst_chk_2068 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2069 (by omega) (by omega)) else (if h : i < 223722 then checkRangeFast_sound ch2A_vst_chk_2070 (by omega) (by omega) else (if h : i < 223922 then checkRangeFast_sound ch2A_vst_chk_2071 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2072 (by omega) (by omega))))
                else
                  if h : i < 224522 then
                    (if h : i < 224256 then (if h : i < 224159 then checkRangeFast_sound ch2A_vst_chk_2073 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2074 (by omega) (by omega)) else (if h : i < 224402 then checkRangeFast_sound ch2A_vst_chk_2075 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2076 (by omega) (by omega)))
                  else
                    (if h : i < 224776 then (if h : i < 224661 then checkRangeFast_sound ch2A_vst_chk_2077 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2078 (by omega) (by omega)) else (if h : i < 224912 then checkRangeFast_sound ch2A_vst_chk_2079 (by omega) (by omega) else (if h : i < 225010 then checkRangeFast_sound ch2A_vst_chk_2080 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2081 (by omega) (by omega))))
        else
          if h : i < 233834 then
            if h : i < 229439 then
              if h : i < 227314 then
                if h : i < 226196 then
                  (if h : i < 225681 then (if h : i < 225463 then (if h : i < 225324 then checkRangeFast_sound ch2A_vst_chk_2082 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2083 (by omega) (by omega)) else (if h : i < 225588 then checkRangeFast_sound ch2A_vst_chk_2084 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2085 (by omega) (by omega))) else (if h : i < 225943 then (if h : i < 225813 then checkRangeFast_sound ch2A_vst_chk_2086 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2087 (by omega) (by omega)) else (if h : i < 226058 then checkRangeFast_sound ch2A_vst_chk_2088 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2089 (by omega) (by omega))))
                else
                  if h : i < 226660 then
                    (if h : i < 226401 then (if h : i < 226305 then checkRangeFast_sound ch2A_vst_chk_2090 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2091 (by omega) (by omega)) else (if h : i < 226547 then checkRangeFast_sound ch2A_vst_chk_2092 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2093 (by omega) (by omega)))
                  else
                    (if h : i < 226958 then (if h : i < 226842 then checkRangeFast_sound ch2A_vst_chk_2094 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2095 (by omega) (by omega)) else (if h : i < 227069 then checkRangeFast_sound ch2A_vst_chk_2096 (by omega) (by omega) else (if h : i < 227169 then checkRangeFast_sound ch2A_vst_chk_2097 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2098 (by omega) (by omega))))
              else
                if h : i < 228312 then
                  (if h : i < 227804 then (if h : i < 227568 then (if h : i < 227410 then checkRangeFast_sound ch2A_vst_chk_2099 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2100 (by omega) (by omega)) else (if h : i < 227662 then checkRangeFast_sound ch2A_vst_chk_2101 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2102 (by omega) (by omega))) else (if h : i < 228046 then (if h : i < 227915 then checkRangeFast_sound ch2A_vst_chk_2103 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2104 (by omega) (by omega)) else (if h : i < 228171 then checkRangeFast_sound ch2A_vst_chk_2105 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2106 (by omega) (by omega))))
                else
                  if h : i < 228829 then
                    (if h : i < 228593 then (if h : i < 228478 then checkRangeFast_sound ch2A_vst_chk_2107 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2108 (by omega) (by omega)) else (if h : i < 228700 then checkRangeFast_sound ch2A_vst_chk_2109 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2110 (by omega) (by omega)))
                  else
                    (if h : i < 229079 then (if h : i < 228931 then checkRangeFast_sound ch2A_vst_chk_2111 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2112 (by omega) (by omega)) else (if h : i < 229168 then checkRangeFast_sound ch2A_vst_chk_2113 (by omega) (by omega) else (if h : i < 229313 then checkRangeFast_sound ch2A_vst_chk_2114 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2115 (by omega) (by omega))))
            else
              if h : i < 231556 then
                if h : i < 230456 then
                  (if h : i < 229909 then (if h : i < 229674 then (if h : i < 229522 then checkRangeFast_sound ch2A_vst_chk_2116 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2117 (by omega) (by omega)) else (if h : i < 229799 then checkRangeFast_sound ch2A_vst_chk_2118 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2119 (by omega) (by omega))) else (if h : i < 230165 then (if h : i < 230050 then checkRangeFast_sound ch2A_vst_chk_2120 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2121 (by omega) (by omega)) else (if h : i < 230286 then checkRangeFast_sound ch2A_vst_chk_2122 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2123 (by omega) (by omega))))
                else
                  if h : i < 230933 then
                    (if h : i < 230686 then (if h : i < 230573 then checkRangeFast_sound ch2A_vst_chk_2124 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2125 (by omega) (by omega)) else (if h : i < 230804 then checkRangeFast_sound ch2A_vst_chk_2126 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2127 (by omega) (by omega)))
                  else
                    (if h : i < 231194 then (if h : i < 231070 then checkRangeFast_sound ch2A_vst_chk_2128 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2129 (by omega) (by omega)) else (if h : i < 231307 then checkRangeFast_sound ch2A_vst_chk_2130 (by omega) (by omega) else (if h : i < 231404 then checkRangeFast_sound ch2A_vst_chk_2131 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2132 (by omega) (by omega))))
              else
                if h : i < 232706 then
                  if h : i < 232035 then
                    (if h : i < 231801 then (if h : i < 231681 then checkRangeFast_sound ch2A_vst_chk_2133 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2134 (by omega) (by omega)) else (if h : i < 231924 then checkRangeFast_sound ch2A_vst_chk_2135 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2136 (by omega) (by omega)))
                  else
                    (if h : i < 232283 then (if h : i < 232172 then checkRangeFast_sound ch2A_vst_chk_2137 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2138 (by omega) (by omega)) else (if h : i < 232459 then checkRangeFast_sound ch2A_vst_chk_2139 (by omega) (by omega) else (if h : i < 232588 then checkRangeFast_sound ch2A_vst_chk_2140 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2141 (by omega) (by omega))))
                else
                  if h : i < 233214 then
                    (if h : i < 232948 then (if h : i < 232830 then checkRangeFast_sound ch2A_vst_chk_2142 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2143 (by omega) (by omega)) else (if h : i < 233068 then checkRangeFast_sound ch2A_vst_chk_2144 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2145 (by omega) (by omega)))
                  else
                    (if h : i < 233435 then (if h : i < 233328 then checkRangeFast_sound ch2A_vst_chk_2146 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2147 (by omega) (by omega)) else (if h : i < 233583 then checkRangeFast_sound ch2A_vst_chk_2148 (by omega) (by omega) else (if h : i < 233683 then checkRangeFast_sound ch2A_vst_chk_2149 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2150 (by omega) (by omega))))
          else
            if h : i < 238399 then
              if h : i < 236111 then
                if h : i < 234853 then
                  (if h : i < 234321 then (if h : i < 234077 then (if h : i < 233950 then checkRangeFast_sound ch2A_vst_chk_2151 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2152 (by omega) (by omega)) else (if h : i < 234229 then checkRangeFast_sound ch2A_vst_chk_2153 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2154 (by omega) (by omega))) else (if h : i < 234606 then (if h : i < 234465 then checkRangeFast_sound ch2A_vst_chk_2155 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2156 (by omega) (by omega)) else (if h : i < 234724 then checkRangeFast_sound ch2A_vst_chk_2157 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2158 (by omega) (by omega))))
                else
                  if h : i < 235445 then
                    (if h : i < 235100 then (if h : i < 234996 then checkRangeFast_sound ch2A_vst_chk_2159 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2160 (by omega) (by omega)) else (if h : i < 235263 then checkRangeFast_sound ch2A_vst_chk_2161 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2162 (by omega) (by omega)))
                  else
                    (if h : i < 235664 then (if h : i < 235561 then checkRangeFast_sound ch2A_vst_chk_2163 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2164 (by omega) (by omega)) else (if h : i < 235789 then checkRangeFast_sound ch2A_vst_chk_2165 (by omega) (by omega) else (if h : i < 235933 then checkRangeFast_sound ch2A_vst_chk_2166 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2167 (by omega) (by omega))))
              else
                if h : i < 237290 then
                  if h : i < 236649 then
                    (if h : i < 236398 then (if h : i < 236270 then checkRangeFast_sound ch2A_vst_chk_2168 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2169 (by omega) (by omega)) else (if h : i < 236536 then checkRangeFast_sound ch2A_vst_chk_2170 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2171 (by omega) (by omega)))
                  else
                    (if h : i < 236908 then (if h : i < 236763 then checkRangeFast_sound ch2A_vst_chk_2172 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2173 (by omega) (by omega)) else (if h : i < 237012 then checkRangeFast_sound ch2A_vst_chk_2174 (by omega) (by omega) else (if h : i < 237164 then checkRangeFast_sound ch2A_vst_chk_2175 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2176 (by omega) (by omega))))
                else
                  if h : i < 237791 then
                    (if h : i < 237529 then (if h : i < 237388 then checkRangeFast_sound ch2A_vst_chk_2177 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2178 (by omega) (by omega)) else (if h : i < 237646 then checkRangeFast_sound ch2A_vst_chk_2179 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2180 (by omega) (by omega)))
                  else
                    (if h : i < 238050 then (if h : i < 237915 then checkRangeFast_sound ch2A_vst_chk_2181 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2182 (by omega) (by omega)) else (if h : i < 238182 then checkRangeFast_sound ch2A_vst_chk_2183 (by omega) (by omega) else (if h : i < 238298 then checkRangeFast_sound ch2A_vst_chk_2184 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2185 (by omega) (by omega))))
            else
              if h : i < 240575 then
                if h : i < 239389 then
                  (if h : i < 238893 then (if h : i < 238634 then (if h : i < 238534 then checkRangeFast_sound ch2A_vst_chk_2186 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2187 (by omega) (by omega)) else (if h : i < 238784 then checkRangeFast_sound ch2A_vst_chk_2188 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2189 (by omega) (by omega))) else (if h : i < 239153 then (if h : i < 239033 then checkRangeFast_sound ch2A_vst_chk_2190 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2191 (by omega) (by omega)) else (if h : i < 239291 then checkRangeFast_sound ch2A_vst_chk_2192 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2193 (by omega) (by omega))))
                else
                  if h : i < 239932 then
                    (if h : i < 239686 then (if h : i < 239555 then checkRangeFast_sound ch2A_vst_chk_2194 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2195 (by omega) (by omega)) else (if h : i < 239794 then checkRangeFast_sound ch2A_vst_chk_2196 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2197 (by omega) (by omega)))
                  else
                    (if h : i < 240186 then (if h : i < 240063 then checkRangeFast_sound ch2A_vst_chk_2198 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2199 (by omega) (by omega)) else (if h : i < 240270 then checkRangeFast_sound ch2A_vst_chk_2200 (by omega) (by omega) else (if h : i < 240453 then checkRangeFast_sound ch2A_vst_chk_2201 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2202 (by omega) (by omega))))
              else
                if h : i < 241827 then
                  if h : i < 241089 then
                    (if h : i < 240837 then (if h : i < 240692 then checkRangeFast_sound ch2A_vst_chk_2203 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2204 (by omega) (by omega)) else (if h : i < 240957 then checkRangeFast_sound ch2A_vst_chk_2205 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2206 (by omega) (by omega)))
                  else
                    (if h : i < 241409 then (if h : i < 241280 then checkRangeFast_sound ch2A_vst_chk_2207 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2208 (by omega) (by omega)) else (if h : i < 241540 then checkRangeFast_sound ch2A_vst_chk_2209 (by omega) (by omega) else (if h : i < 241678 then checkRangeFast_sound ch2A_vst_chk_2210 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2211 (by omega) (by omega))))
                else
                  if h : i < 242448 then
                    (if h : i < 242145 then (if h : i < 242001 then checkRangeFast_sound ch2A_vst_chk_2212 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2213 (by omega) (by omega)) else (if h : i < 242295 then checkRangeFast_sound ch2A_vst_chk_2214 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2215 (by omega) (by omega)))
                  else
                    (if h : i < 242750 then (if h : i < 242600 then checkRangeFast_sound ch2A_vst_chk_2216 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2217 (by omega) (by omega)) else (if h : i < 242888 then checkRangeFast_sound ch2A_vst_chk_2218 (by omega) (by omega) else (if h : i < 243057 then checkRangeFast_sound ch2A_vst_chk_2219 (by omega) (by omega) else checkRangeFast_sound ch2A_vst_chk_2220 (by omega) (by omega))))

private theorem ch2A_vst_all : ∀ i < 243226, (checkVStepAt ch2A_Ns ch2A_Nrcp ch2A_vecs ch2A_stepTbl ch2A_vStep) i = true := fun i hi =>
  if h1 : i < 110563 then
    if h2 : i < 52827 then ch2A_vst_all_0 i h2 else ch2A_vst_all_1 i (by omega) h1
  else
    if h2 : i < 175759 then ch2A_vst_all_2 i (by omega) h2 else ch2A_vst_all_3 i (by omega) hi

private theorem ch2A_pe_all : ∀ i < 105386, (checkPEdgeByVStepAt ch2A_Mv ch2A_pools ch2A_vStep ch2A_peByP1) i = true := fun i hi =>
  if h : i < 49102 then
    if h : i < 23374 then
      if h : i < 11654 then
        if h : i < 6365 then
          if h : i < 3594 then
            if h : i < 2072 then
              if h : i < 1177 then
                (if h : i < 611 then (if h : i < 312 then (if h : i < 155 then checkRangeFast_sound ch2A_pe_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1 (by omega) (by omega)) else (if h : i < 449 then checkRangeFast_sound ch2A_pe_chk_2 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_3 (by omega) (by omega))) else (if h : i < 902 then (if h : i < 758 then checkRangeFast_sound ch2A_pe_chk_4 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_5 (by omega) (by omega)) else (if h : i < 1045 then checkRangeFast_sound ch2A_pe_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_7 (by omega) (by omega))))
              else
                (if h : i < 1644 then (if h : i < 1410 then (if h : i < 1259 then checkRangeFast_sound ch2A_pe_chk_8 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_9 (by omega) (by omega)) else (if h : i < 1528 then checkRangeFast_sound ch2A_pe_chk_10 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_11 (by omega) (by omega))) else (if h : i < 1866 then (if h : i < 1705 then checkRangeFast_sound ch2A_pe_chk_12 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_13 (by omega) (by omega)) else (if h : i < 1970 then checkRangeFast_sound ch2A_pe_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_15 (by omega) (by omega))))
            else
              if h : i < 2762 then
                (if h : i < 2438 then (if h : i < 2215 then (if h : i < 2169 then checkRangeFast_sound ch2A_pe_chk_16 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_17 (by omega) (by omega)) else (if h : i < 2359 then checkRangeFast_sound ch2A_pe_chk_18 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_19 (by omega) (by omega))) else (if h : i < 2639 then (if h : i < 2539 then checkRangeFast_sound ch2A_pe_chk_20 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_21 (by omega) (by omega)) else (if h : i < 2729 then checkRangeFast_sound ch2A_pe_chk_22 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_23 (by omega) (by omega))))
              else
                if h : i < 3149 then
                  (if h : i < 2977 then (if h : i < 2864 then checkRangeFast_sound ch2A_pe_chk_24 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_25 (by omega) (by omega)) else (if h : i < 3065 then checkRangeFast_sound ch2A_pe_chk_26 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_27 (by omega) (by omega)))
                else
                  (if h : i < 3325 then (if h : i < 3259 then checkRangeFast_sound ch2A_pe_chk_28 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_29 (by omega) (by omega)) else (if h : i < 3363 then checkRangeFast_sound ch2A_pe_chk_30 (by omega) (by omega) else (if h : i < 3513 then checkRangeFast_sound ch2A_pe_chk_31 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_32 (by omega) (by omega))))
          else
            if h : i < 5111 then
              if h : i < 4306 then
                (if h : i < 3942 then (if h : i < 3783 then (if h : i < 3692 then checkRangeFast_sound ch2A_pe_chk_33 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_34 (by omega) (by omega)) else (if h : i < 3909 then checkRangeFast_sound ch2A_pe_chk_35 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_36 (by omega) (by omega))) else (if h : i < 4142 then (if h : i < 3999 then checkRangeFast_sound ch2A_pe_chk_37 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_38 (by omega) (by omega)) else (if h : i < 4209 then checkRangeFast_sound ch2A_pe_chk_39 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_40 (by omega) (by omega))))
              else
                if h : i < 4607 then
                  (if h : i < 4514 then (if h : i < 4404 then checkRangeFast_sound ch2A_pe_chk_41 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_42 (by omega) (by omega)) else (if h : i < 4547 then checkRangeFast_sound ch2A_pe_chk_43 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_44 (by omega) (by omega)))
                else
                  (if h : i < 4813 then (if h : i < 4749 then checkRangeFast_sound ch2A_pe_chk_45 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_46 (by omega) (by omega)) else (if h : i < 4904 then checkRangeFast_sound ch2A_pe_chk_47 (by omega) (by omega) else (if h : i < 4993 then checkRangeFast_sound ch2A_pe_chk_48 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_49 (by omega) (by omega))))
            else
              if h : i < 5730 then
                (if h : i < 5399 then (if h : i < 5185 then (if h : i < 5141 then checkRangeFast_sound ch2A_pe_chk_50 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_51 (by omega) (by omega)) else (if h : i < 5322 then checkRangeFast_sound ch2A_pe_chk_52 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_53 (by omega) (by omega))) else (if h : i < 5558 then (if h : i < 5490 then checkRangeFast_sound ch2A_pe_chk_54 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_55 (by omega) (by omega)) else (if h : i < 5665 then checkRangeFast_sound ch2A_pe_chk_56 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_57 (by omega) (by omega))))
              else
                if h : i < 6025 then
                  (if h : i < 5857 then (if h : i < 5754 then checkRangeFast_sound ch2A_pe_chk_58 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_59 (by omega) (by omega)) else (if h : i < 5972 then checkRangeFast_sound ch2A_pe_chk_60 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_61 (by omega) (by omega)))
                else
                  (if h : i < 6168 then (if h : i < 6103 then checkRangeFast_sound ch2A_pe_chk_62 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_63 (by omega) (by omega)) else (if h : i < 6291 then checkRangeFast_sound ch2A_pe_chk_64 (by omega) (by omega) else (if h : i < 6338 then checkRangeFast_sound ch2A_pe_chk_65 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_66 (by omega) (by omega))))
        else
          if h : i < 9309 then
            if h : i < 7808 then
              if h : i < 7033 then
                (if h : i < 6734 then (if h : i < 6589 then (if h : i < 6485 then checkRangeFast_sound ch2A_pe_chk_67 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_68 (by omega) (by omega)) else (if h : i < 6669 then checkRangeFast_sound ch2A_pe_chk_69 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_70 (by omega) (by omega))) else (if h : i < 6918 then (if h : i < 6832 then checkRangeFast_sound ch2A_pe_chk_71 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_72 (by omega) (by omega)) else (if h : i < 6946 then checkRangeFast_sound ch2A_pe_chk_73 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_74 (by omega) (by omega))))
              else
                if h : i < 7375 then
                  (if h : i < 7208 then (if h : i < 7155 then checkRangeFast_sound ch2A_pe_chk_75 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_76 (by omega) (by omega)) else (if h : i < 7301 then checkRangeFast_sound ch2A_pe_chk_77 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_78 (by omega) (by omega)))
                else
                  (if h : i < 7539 then (if h : i < 7505 then checkRangeFast_sound ch2A_pe_chk_79 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_80 (by omega) (by omega)) else (if h : i < 7590 then checkRangeFast_sound ch2A_pe_chk_81 (by omega) (by omega) else (if h : i < 7737 then checkRangeFast_sound ch2A_pe_chk_82 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_83 (by omega) (by omega))))
            else
              if h : i < 8482 then
                (if h : i < 8103 then (if h : i < 7980 then (if h : i < 7883 then checkRangeFast_sound ch2A_pe_chk_84 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_85 (by omega) (by omega)) else (if h : i < 8074 then checkRangeFast_sound ch2A_pe_chk_86 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_87 (by omega) (by omega))) else (if h : i < 8323 then (if h : i < 8219 then checkRangeFast_sound ch2A_pe_chk_88 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_89 (by omega) (by omega)) else (if h : i < 8408 then checkRangeFast_sound ch2A_pe_chk_90 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_91 (by omega) (by omega))))
              else
                if h : i < 8844 then
                  (if h : i < 8658 then (if h : i < 8608 then checkRangeFast_sound ch2A_pe_chk_92 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_93 (by omega) (by omega)) else (if h : i < 8712 then checkRangeFast_sound ch2A_pe_chk_94 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_95 (by omega) (by omega)))
                else
                  (if h : i < 9010 then (if h : i < 8939 then checkRangeFast_sound ch2A_pe_chk_96 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_97 (by omega) (by omega)) else (if h : i < 9133 then checkRangeFast_sound ch2A_pe_chk_98 (by omega) (by omega) else (if h : i < 9174 then checkRangeFast_sound ch2A_pe_chk_99 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_100 (by omega) (by omega))))
          else
            if h : i < 10508 then
              if h : i < 9938 then
                (if h : i < 9665 then (if h : i < 9533 then (if h : i < 9405 then checkRangeFast_sound ch2A_pe_chk_101 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_102 (by omega) (by omega)) else (if h : i < 9559 then checkRangeFast_sound ch2A_pe_chk_103 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_104 (by omega) (by omega))) else (if h : i < 9814 then (if h : i < 9732 then checkRangeFast_sound ch2A_pe_chk_105 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_106 (by omega) (by omega)) else (if h : i < 9838 then checkRangeFast_sound ch2A_pe_chk_107 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_108 (by omega) (by omega))))
              else
                if h : i < 10196 then
                  (if h : i < 10086 then (if h : i < 9997 then checkRangeFast_sound ch2A_pe_chk_109 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_110 (by omega) (by omega)) else (if h : i < 10107 then checkRangeFast_sound ch2A_pe_chk_111 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_112 (by omega) (by omega)))
                else
                  (if h : i < 10327 then (if h : i < 10266 then checkRangeFast_sound ch2A_pe_chk_113 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_114 (by omega) (by omega)) else (if h : i < 10382 then checkRangeFast_sound ch2A_pe_chk_115 (by omega) (by omega) else (if h : i < 10441 then checkRangeFast_sound ch2A_pe_chk_116 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_117 (by omega) (by omega))))
            else
              if h : i < 11033 then
                (if h : i < 10773 then (if h : i < 10652 then (if h : i < 10574 then checkRangeFast_sound ch2A_pe_chk_118 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_119 (by omega) (by omega)) else (if h : i < 10673 then checkRangeFast_sound ch2A_pe_chk_120 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_121 (by omega) (by omega))) else (if h : i < 10923 then (if h : i < 10833 then checkRangeFast_sound ch2A_pe_chk_122 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_123 (by omega) (by omega)) else (if h : i < 10946 then checkRangeFast_sound ch2A_pe_chk_124 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_125 (by omega) (by omega))))
              else
                if h : i < 11289 then
                  (if h : i < 11168 then (if h : i < 11107 then checkRangeFast_sound ch2A_pe_chk_126 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_127 (by omega) (by omega)) else (if h : i < 11223 then checkRangeFast_sound ch2A_pe_chk_128 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_129 (by omega) (by omega)))
                else
                  (if h : i < 11439 then (if h : i < 11373 then checkRangeFast_sound ch2A_pe_chk_130 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_131 (by omega) (by omega)) else (if h : i < 11499 then checkRangeFast_sound ch2A_pe_chk_132 (by omega) (by omega) else (if h : i < 11573 then checkRangeFast_sound ch2A_pe_chk_133 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_134 (by omega) (by omega))))
      else
        if h : i < 17976 then
          if h : i < 15235 then
            if h : i < 13440 then
              if h : i < 12301 then
                (if h : i < 11956 then (if h : i < 11776 then (if h : i < 11731 then checkRangeFast_sound ch2A_pe_chk_135 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_136 (by omega) (by omega)) else (if h : i < 11884 then checkRangeFast_sound ch2A_pe_chk_137 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_138 (by omega) (by omega))) else (if h : i < 12128 then (if h : i < 12042 then checkRangeFast_sound ch2A_pe_chk_139 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_140 (by omega) (by omega)) else (if h : i < 12209 then checkRangeFast_sound ch2A_pe_chk_141 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_142 (by omega) (by omega))))
              else
                if h : i < 12692 then
                  (if h : i < 12486 then (if h : i < 12392 then checkRangeFast_sound ch2A_pe_chk_143 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_144 (by omega) (by omega)) else (if h : i < 12579 then checkRangeFast_sound ch2A_pe_chk_145 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_146 (by omega) (by omega)))
                else
                  (if h : i < 13023 then (if h : i < 12832 then checkRangeFast_sound ch2A_pe_chk_147 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_148 (by omega) (by omega)) else (if h : i < 13190 then checkRangeFast_sound ch2A_pe_chk_149 (by omega) (by omega) else (if h : i < 13325 then checkRangeFast_sound ch2A_pe_chk_150 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_151 (by omega) (by omega))))
            else
              if h : i < 14386 then
                (if h : i < 13951 then (if h : i < 13714 then (if h : i < 13585 then checkRangeFast_sound ch2A_pe_chk_152 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_153 (by omega) (by omega)) else (if h : i < 13816 then checkRangeFast_sound ch2A_pe_chk_154 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_155 (by omega) (by omega))) else (if h : i < 14124 then (if h : i < 14079 then checkRangeFast_sound ch2A_pe_chk_156 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_157 (by omega) (by omega)) else (if h : i < 14276 then checkRangeFast_sound ch2A_pe_chk_158 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_159 (by omega) (by omega))))
              else
                if h : i < 14766 then
                  (if h : i < 14563 then (if h : i < 14506 then checkRangeFast_sound ch2A_pe_chk_160 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_161 (by omega) (by omega)) else (if h : i < 14620 then checkRangeFast_sound ch2A_pe_chk_162 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_163 (by omega) (by omega)))
                else
                  (if h : i < 14968 then (if h : i < 14862 then checkRangeFast_sound ch2A_pe_chk_164 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_165 (by omega) (by omega)) else (if h : i < 15062 then checkRangeFast_sound ch2A_pe_chk_166 (by omega) (by omega) else (if h : i < 15096 then checkRangeFast_sound ch2A_pe_chk_167 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_168 (by omega) (by omega))))
          else
            if h : i < 16587 then
              if h : i < 15907 then
                (if h : i < 15576 then (if h : i < 15407 then (if h : i < 15330 then checkRangeFast_sound ch2A_pe_chk_169 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_170 (by omega) (by omega)) else (if h : i < 15538 then checkRangeFast_sound ch2A_pe_chk_171 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_172 (by omega) (by omega))) else (if h : i < 15747 then (if h : i < 15618 then checkRangeFast_sound ch2A_pe_chk_173 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_174 (by omega) (by omega)) else (if h : i < 15825 then checkRangeFast_sound ch2A_pe_chk_175 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_176 (by omega) (by omega))))
              else
                if h : i < 16257 then
                  (if h : i < 16068 then (if h : i < 16030 then checkRangeFast_sound ch2A_pe_chk_177 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_178 (by omega) (by omega)) else (if h : i < 16122 then checkRangeFast_sound ch2A_pe_chk_179 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_180 (by omega) (by omega)))
                else
                  (if h : i < 16402 then (if h : i < 16335 then checkRangeFast_sound ch2A_pe_chk_181 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_182 (by omega) (by omega)) else (if h : i < 16521 then checkRangeFast_sound ch2A_pe_chk_183 (by omega) (by omega) else (if h : i < 16553 then checkRangeFast_sound ch2A_pe_chk_184 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_185 (by omega) (by omega))))
            else
              if h : i < 17256 then
                (if h : i < 16983 then (if h : i < 16810 then (if h : i < 16728 then checkRangeFast_sound ch2A_pe_chk_186 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_187 (by omega) (by omega)) else (if h : i < 16874 then checkRangeFast_sound ch2A_pe_chk_188 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_189 (by omega) (by omega))) else (if h : i < 17065 then (if h : i < 17039 then checkRangeFast_sound ch2A_pe_chk_190 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_191 (by omega) (by omega)) else (if h : i < 17176 then checkRangeFast_sound ch2A_pe_chk_192 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_193 (by omega) (by omega))))
              else
                if h : i < 17524 then
                  (if h : i < 17433 then (if h : i < 17340 then checkRangeFast_sound ch2A_pe_chk_194 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_195 (by omega) (by omega)) else (if h : i < 17500 then checkRangeFast_sound ch2A_pe_chk_196 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_197 (by omega) (by omega)))
                else
                  (if h : i < 17720 then (if h : i < 17626 then checkRangeFast_sound ch2A_pe_chk_198 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_199 (by omega) (by omega)) else (if h : i < 17804 then checkRangeFast_sound ch2A_pe_chk_200 (by omega) (by omega) else (if h : i < 17895 then checkRangeFast_sound ch2A_pe_chk_201 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_202 (by omega) (by omega))))
        else
          if h : i < 20430 then
            if h : i < 19248 then
              if h : i < 18602 then
                (if h : i < 18284 then (if h : i < 18118 then (if h : i < 18004 then checkRangeFast_sound ch2A_pe_chk_203 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_204 (by omega) (by omega)) else (if h : i < 18200 then checkRangeFast_sound ch2A_pe_chk_205 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_206 (by omega) (by omega))) else (if h : i < 18435 then (if h : i < 18411 then checkRangeFast_sound ch2A_pe_chk_207 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_208 (by omega) (by omega)) else (if h : i < 18485 then checkRangeFast_sound ch2A_pe_chk_209 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_210 (by omega) (by omega))))
              else
                if h : i < 18870 then
                  (if h : i < 18761 then (if h : i < 18680 then checkRangeFast_sound ch2A_pe_chk_211 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_212 (by omega) (by omega)) else (if h : i < 18835 then checkRangeFast_sound ch2A_pe_chk_213 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_214 (by omega) (by omega)))
                else
                  (if h : i < 19060 then (if h : i < 18985 then checkRangeFast_sound ch2A_pe_chk_215 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_216 (by omega) (by omega)) else (if h : i < 19153 then checkRangeFast_sound ch2A_pe_chk_217 (by omega) (by omega) else (if h : i < 19208 then checkRangeFast_sound ch2A_pe_chk_218 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_219 (by omega) (by omega))))
            else
              if h : i < 19798 then
                (if h : i < 19530 then (if h : i < 19420 then (if h : i < 19346 then checkRangeFast_sound ch2A_pe_chk_220 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_221 (by omega) (by omega)) else (if h : i < 19511 then checkRangeFast_sound ch2A_pe_chk_222 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_223 (by omega) (by omega))) else (if h : i < 19687 then (if h : i < 19626 then checkRangeFast_sound ch2A_pe_chk_224 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_225 (by omega) (by omega)) else (if h : i < 19773 then checkRangeFast_sound ch2A_pe_chk_226 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_227 (by omega) (by omega))))
              else
                if h : i < 20077 then
                  (if h : i < 19956 then (if h : i < 19882 then checkRangeFast_sound ch2A_pe_chk_228 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_229 (by omega) (by omega)) else (if h : i < 20022 then checkRangeFast_sound ch2A_pe_chk_230 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_231 (by omega) (by omega)))
                else
                  (if h : i < 20239 then (if h : i < 20154 then checkRangeFast_sound ch2A_pe_chk_232 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_233 (by omega) (by omega)) else (if h : i < 20303 then checkRangeFast_sound ch2A_pe_chk_234 (by omega) (by omega) else (if h : i < 20350 then checkRangeFast_sound ch2A_pe_chk_235 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_236 (by omega) (by omega))))
          else
            if h : i < 21656 then
              if h : i < 20996 then
                (if h : i < 20721 then (if h : i < 20590 then (if h : i < 20514 then checkRangeFast_sound ch2A_pe_chk_237 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_238 (by omega) (by omega)) else (if h : i < 20628 then checkRangeFast_sound ch2A_pe_chk_239 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_240 (by omega) (by omega))) else (if h : i < 20875 then (if h : i < 20790 then checkRangeFast_sound ch2A_pe_chk_241 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_242 (by omega) (by omega)) else (if h : i < 20901 then checkRangeFast_sound ch2A_pe_chk_243 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_244 (by omega) (by omega))))
              else
                if h : i < 21285 then
                  (if h : i < 21156 then (if h : i < 21066 then checkRangeFast_sound ch2A_pe_chk_245 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_246 (by omega) (by omega)) else (if h : i < 21178 then checkRangeFast_sound ch2A_pe_chk_247 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_248 (by omega) (by omega)))
                else
                  (if h : i < 21438 then (if h : i < 21357 then checkRangeFast_sound ch2A_pe_chk_249 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_250 (by omega) (by omega)) else (if h : i < 21471 then checkRangeFast_sound ch2A_pe_chk_251 (by omega) (by omega) else (if h : i < 21577 then checkRangeFast_sound ch2A_pe_chk_252 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_253 (by omega) (by omega))))
            else
              if h : i < 22348 then
                (if h : i < 21985 then (if h : i < 21814 then (if h : i < 21718 then checkRangeFast_sound ch2A_pe_chk_254 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_255 (by omega) (by omega)) else (if h : i < 21888 then checkRangeFast_sound ch2A_pe_chk_256 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_257 (by omega) (by omega))) else (if h : i < 22157 then (if h : i < 22063 then checkRangeFast_sound ch2A_pe_chk_258 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_259 (by omega) (by omega)) else (if h : i < 22254 then checkRangeFast_sound ch2A_pe_chk_260 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_261 (by omega) (by omega))))
              else
                if h : i < 22780 then
                  (if h : i < 22550 then (if h : i < 22445 then checkRangeFast_sound ch2A_pe_chk_262 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_263 (by omega) (by omega)) else (if h : i < 22666 then checkRangeFast_sound ch2A_pe_chk_264 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_265 (by omega) (by omega)))
                else
                  (if h : i < 23061 then (if h : i < 22926 then checkRangeFast_sound ch2A_pe_chk_266 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_267 (by omega) (by omega)) else (if h : i < 23145 then checkRangeFast_sound ch2A_pe_chk_268 (by omega) (by omega) else (if h : i < 23279 then checkRangeFast_sound ch2A_pe_chk_269 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_270 (by omega) (by omega))))
    else
      if h : i < 36832 then
        if h : i < 30225 then
          if h : i < 26465 then
            if h : i < 25027 then
              if h : i < 24203 then
                (if h : i < 23767 then (if h : i < 23600 then (if h : i < 23494 then checkRangeFast_sound ch2A_pe_chk_271 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_272 (by omega) (by omega)) else (if h : i < 23694 then checkRangeFast_sound ch2A_pe_chk_273 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_274 (by omega) (by omega))) else (if h : i < 23974 then (if h : i < 23872 then checkRangeFast_sound ch2A_pe_chk_275 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_276 (by omega) (by omega)) else (if h : i < 24080 then checkRangeFast_sound ch2A_pe_chk_277 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_278 (by omega) (by omega))))
              else
                if h : i < 24575 then
                  (if h : i < 24369 then (if h : i < 24254 then checkRangeFast_sound ch2A_pe_chk_279 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_280 (by omega) (by omega)) else (if h : i < 24473 then checkRangeFast_sound ch2A_pe_chk_281 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_282 (by omega) (by omega)))
                else
                  (if h : i < 24754 then (if h : i < 24692 then checkRangeFast_sound ch2A_pe_chk_283 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_284 (by omega) (by omega)) else (if h : i < 24796 then checkRangeFast_sound ch2A_pe_chk_285 (by omega) (by omega) else (if h : i < 24939 then checkRangeFast_sound ch2A_pe_chk_286 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_287 (by omega) (by omega))))
            else
              if h : i < 25699 then
                (if h : i < 25340 then (if h : i < 25190 then (if h : i < 25111 then checkRangeFast_sound ch2A_pe_chk_288 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_289 (by omega) (by omega)) else (if h : i < 25293 then checkRangeFast_sound ch2A_pe_chk_290 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_291 (by omega) (by omega))) else (if h : i < 25500 then (if h : i < 25378 then checkRangeFast_sound ch2A_pe_chk_292 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_293 (by omega) (by omega)) else (if h : i < 25601 then checkRangeFast_sound ch2A_pe_chk_294 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_295 (by omega) (by omega))))
              else
                if h : i < 25987 then
                  (if h : i < 25878 then (if h : i < 25777 then checkRangeFast_sound ch2A_pe_chk_296 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_297 (by omega) (by omega)) else (if h : i < 25949 then checkRangeFast_sound ch2A_pe_chk_298 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_299 (by omega) (by omega)))
                else
                  (if h : i < 26209 then (if h : i < 26099 then checkRangeFast_sound ch2A_pe_chk_300 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_301 (by omega) (by omega)) else (if h : i < 26291 then checkRangeFast_sound ch2A_pe_chk_302 (by omega) (by omega) else (if h : i < 26366 then checkRangeFast_sound ch2A_pe_chk_303 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_304 (by omega) (by omega))))
          else
            if h : i < 28065 then
              if h : i < 27225 then
                (if h : i < 26822 then (if h : i < 26586 then (if h : i < 26540 then checkRangeFast_sound ch2A_pe_chk_305 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_306 (by omega) (by omega)) else (if h : i < 26727 then checkRangeFast_sound ch2A_pe_chk_307 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_308 (by omega) (by omega))) else (if h : i < 27058 then (if h : i < 26928 then checkRangeFast_sound ch2A_pe_chk_309 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_310 (by omega) (by omega)) else (if h : i < 27134 then checkRangeFast_sound ch2A_pe_chk_311 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_312 (by omega) (by omega))))
              else
                if h : i < 27587 then
                  (if h : i < 27418 then (if h : i < 27322 then checkRangeFast_sound ch2A_pe_chk_313 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_314 (by omega) (by omega)) else (if h : i < 27550 then checkRangeFast_sound ch2A_pe_chk_315 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_316 (by omega) (by omega)))
                else
                  (if h : i < 27793 then (if h : i < 27693 then checkRangeFast_sound ch2A_pe_chk_317 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_318 (by omega) (by omega)) else (if h : i < 27877 then checkRangeFast_sound ch2A_pe_chk_319 (by omega) (by omega) else (if h : i < 27964 then checkRangeFast_sound ch2A_pe_chk_320 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_321 (by omega) (by omega))))
            else
              if h : i < 29091 then
                (if h : i < 28517 then (if h : i < 28278 then (if h : i < 28156 then checkRangeFast_sound ch2A_pe_chk_322 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_323 (by omega) (by omega)) else (if h : i < 28383 then checkRangeFast_sound ch2A_pe_chk_324 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_325 (by omega) (by omega))) else (if h : i < 28738 then (if h : i < 28631 then checkRangeFast_sound ch2A_pe_chk_326 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_327 (by omega) (by omega)) else (if h : i < 28870 then checkRangeFast_sound ch2A_pe_chk_328 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_329 (by omega) (by omega))))
              else
                if h : i < 29597 then
                  (if h : i < 29383 then (if h : i < 29249 then checkRangeFast_sound ch2A_pe_chk_330 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_331 (by omega) (by omega)) else (if h : i < 29505 then checkRangeFast_sound ch2A_pe_chk_332 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_333 (by omega) (by omega)))
                else
                  (if h : i < 29751 then (if h : i < 29663 then checkRangeFast_sound ch2A_pe_chk_334 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_335 (by omega) (by omega)) else (if h : i < 29918 then checkRangeFast_sound ch2A_pe_chk_336 (by omega) (by omega) else (if h : i < 30067 then checkRangeFast_sound ch2A_pe_chk_337 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_338 (by omega) (by omega))))
        else
          if h : i < 33694 then
            if h : i < 31988 then
              if h : i < 31089 then
                (if h : i < 30668 then (if h : i < 30483 then (if h : i < 30324 then checkRangeFast_sound ch2A_pe_chk_339 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_340 (by omega) (by omega)) else (if h : i < 30605 then checkRangeFast_sound ch2A_pe_chk_341 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_342 (by omega) (by omega))) else (if h : i < 30925 then (if h : i < 30807 then checkRangeFast_sound ch2A_pe_chk_343 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_344 (by omega) (by omega)) else (if h : i < 31030 then checkRangeFast_sound ch2A_pe_chk_345 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_346 (by omega) (by omega))))
              else
                if h : i < 31502 then
                  (if h : i < 31337 then (if h : i < 31244 then checkRangeFast_sound ch2A_pe_chk_347 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_348 (by omega) (by omega)) else (if h : i < 31430 then checkRangeFast_sound ch2A_pe_chk_349 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_350 (by omega) (by omega)))
                else
                  (if h : i < 31708 then (if h : i < 31574 then checkRangeFast_sound ch2A_pe_chk_351 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_352 (by omega) (by omega)) else (if h : i < 31801 then checkRangeFast_sound ch2A_pe_chk_353 (by omega) (by omega) else (if h : i < 31871 then checkRangeFast_sound ch2A_pe_chk_354 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_355 (by omega) (by omega))))
            else
              if h : i < 32767 then
                (if h : i < 32353 then (if h : i < 32157 then (if h : i < 32037 then checkRangeFast_sound ch2A_pe_chk_356 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_357 (by omega) (by omega)) else (if h : i < 32264 then checkRangeFast_sound ch2A_pe_chk_358 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_359 (by omega) (by omega))) else (if h : i < 32563 then (if h : i < 32459 then checkRangeFast_sound ch2A_pe_chk_360 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_361 (by omega) (by omega)) else (if h : i < 32662 then checkRangeFast_sound ch2A_pe_chk_362 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_363 (by omega) (by omega))))
              else
                if h : i < 33220 then
                  (if h : i < 32986 then (if h : i < 32886 then checkRangeFast_sound ch2A_pe_chk_364 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_365 (by omega) (by omega)) else (if h : i < 33094 then checkRangeFast_sound ch2A_pe_chk_366 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_367 (by omega) (by omega)))
                else
                  (if h : i < 33399 then (if h : i < 33308 then checkRangeFast_sound ch2A_pe_chk_368 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_369 (by omega) (by omega)) else (if h : i < 33494 then checkRangeFast_sound ch2A_pe_chk_370 (by omega) (by omega) else (if h : i < 33595 then checkRangeFast_sound ch2A_pe_chk_371 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_372 (by omega) (by omega))))
          else
            if h : i < 35574 then
              if h : i < 34660 then
                (if h : i < 34079 then (if h : i < 33870 then (if h : i < 33779 then checkRangeFast_sound ch2A_pe_chk_373 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_374 (by omega) (by omega)) else (if h : i < 33952 then checkRangeFast_sound ch2A_pe_chk_375 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_376 (by omega) (by omega))) else (if h : i < 34404 then (if h : i < 34200 then checkRangeFast_sound ch2A_pe_chk_377 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_378 (by omega) (by omega)) else (if h : i < 34528 then checkRangeFast_sound ch2A_pe_chk_379 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_380 (by omega) (by omega))))
              else
                if h : i < 35104 then
                  (if h : i < 34912 then (if h : i < 34801 then checkRangeFast_sound ch2A_pe_chk_381 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_382 (by omega) (by omega)) else (if h : i < 35050 then checkRangeFast_sound ch2A_pe_chk_383 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_384 (by omega) (by omega)))
                else
                  (if h : i < 35322 then (if h : i < 35230 then checkRangeFast_sound ch2A_pe_chk_385 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_386 (by omega) (by omega)) else (if h : i < 35415 then checkRangeFast_sound ch2A_pe_chk_387 (by omega) (by omega) else (if h : i < 35491 then checkRangeFast_sound ch2A_pe_chk_388 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_389 (by omega) (by omega))))
            else
              if h : i < 36219 then
                (if h : i < 35901 then (if h : i < 35745 then (if h : i < 35653 then checkRangeFast_sound ch2A_pe_chk_390 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_391 (by omega) (by omega)) else (if h : i < 35834 then checkRangeFast_sound ch2A_pe_chk_392 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_393 (by omega) (by omega))) else (if h : i < 36083 then (if h : i < 35988 then checkRangeFast_sound ch2A_pe_chk_394 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_395 (by omega) (by omega)) else (if h : i < 36127 then checkRangeFast_sound ch2A_pe_chk_396 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_397 (by omega) (by omega))))
              else
                if h : i < 36503 then
                  (if h : i < 36387 then (if h : i < 36293 then checkRangeFast_sound ch2A_pe_chk_398 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_399 (by omega) (by omega)) else (if h : i < 36414 then checkRangeFast_sound ch2A_pe_chk_400 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_401 (by omega) (by omega)))
                else
                  (if h : i < 36643 then (if h : i < 36572 then checkRangeFast_sound ch2A_pe_chk_402 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_403 (by omega) (by omega)) else (if h : i < 36695 then checkRangeFast_sound ch2A_pe_chk_404 (by omega) (by omega) else (if h : i < 36764 then checkRangeFast_sound ch2A_pe_chk_405 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_406 (by omega) (by omega))))
      else
        if h : i < 40978 then
          if h : i < 38880 then
            if h : i < 37896 then
              if h : i < 37356 then
                (if h : i < 37102 then (if h : i < 36975 then (if h : i < 36898 then checkRangeFast_sound ch2A_pe_chk_407 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_408 (by omega) (by omega)) else (if h : i < 37012 then checkRangeFast_sound ch2A_pe_chk_409 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_410 (by omega) (by omega))) else (if h : i < 37246 then (if h : i < 37158 then checkRangeFast_sound ch2A_pe_chk_411 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_412 (by omega) (by omega)) else (if h : i < 37268 then checkRangeFast_sound ch2A_pe_chk_413 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_414 (by omega) (by omega))))
              else
                if h : i < 37579 then
                  (if h : i < 37486 then (if h : i < 37424 then checkRangeFast_sound ch2A_pe_chk_415 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_416 (by omega) (by omega)) else (if h : i < 37540 then checkRangeFast_sound ch2A_pe_chk_417 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_418 (by omega) (by omega)))
                else
                  (if h : i < 37721 then (if h : i < 37666 then checkRangeFast_sound ch2A_pe_chk_419 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_420 (by omega) (by omega)) else (if h : i < 37805 then checkRangeFast_sound ch2A_pe_chk_421 (by omega) (by omega) else (if h : i < 37831 then checkRangeFast_sound ch2A_pe_chk_422 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_423 (by omega) (by omega))))
            else
              if h : i < 38389 then
                (if h : i < 38120 then (if h : i < 38017 then (if h : i < 37955 then checkRangeFast_sound ch2A_pe_chk_424 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_425 (by omega) (by omega)) else (if h : i < 38100 then checkRangeFast_sound ch2A_pe_chk_426 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_427 (by omega) (by omega))) else (if h : i < 38261 then (if h : i < 38204 then checkRangeFast_sound ch2A_pe_chk_428 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_429 (by omega) (by omega)) else (if h : i < 38312 then checkRangeFast_sound ch2A_pe_chk_430 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_431 (by omega) (by omega))))
              else
                if h : i < 38602 then
                  (if h : i < 38487 then (if h : i < 38409 then checkRangeFast_sound ch2A_pe_chk_432 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_433 (by omega) (by omega)) else (if h : i < 38546 then checkRangeFast_sound ch2A_pe_chk_434 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_435 (by omega) (by omega)))
                else
                  (if h : i < 38700 then (if h : i < 38680 then checkRangeFast_sound ch2A_pe_chk_436 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_437 (by omega) (by omega)) else (if h : i < 38777 then checkRangeFast_sound ch2A_pe_chk_438 (by omega) (by omega) else (if h : i < 38827 then checkRangeFast_sound ch2A_pe_chk_439 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_440 (by omega) (by omega))))
          else
            if h : i < 39857 then
              if h : i < 39342 then
                (if h : i < 39113 then (if h : i < 38986 then (if h : i < 38961 then checkRangeFast_sound ch2A_pe_chk_441 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_442 (by omega) (by omega)) else (if h : i < 39048 then checkRangeFast_sound ch2A_pe_chk_443 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_444 (by omega) (by omega))) else (if h : i < 39248 then (if h : i < 39168 then checkRangeFast_sound ch2A_pe_chk_445 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_446 (by omega) (by omega)) else (if h : i < 39277 then checkRangeFast_sound ch2A_pe_chk_447 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_448 (by omega) (by omega))))
              else
                if h : i < 39564 then
                  (if h : i < 39460 then (if h : i < 39401 then checkRangeFast_sound ch2A_pe_chk_449 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_450 (by omega) (by omega)) else (if h : i < 39543 then checkRangeFast_sound ch2A_pe_chk_451 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_452 (by omega) (by omega)))
                else
                  (if h : i < 39713 then (if h : i < 39648 then checkRangeFast_sound ch2A_pe_chk_453 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_454 (by omega) (by omega)) else (if h : i < 39767 then checkRangeFast_sound ch2A_pe_chk_455 (by omega) (by omega) else (if h : i < 39837 then checkRangeFast_sound ch2A_pe_chk_456 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_457 (by omega) (by omega))))
            else
              if h : i < 40399 then
                (if h : i < 40131 then (if h : i < 40015 then (if h : i < 39956 then checkRangeFast_sound ch2A_pe_chk_458 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_459 (by omega) (by omega)) else (if h : i < 40071 then checkRangeFast_sound ch2A_pe_chk_460 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_461 (by omega) (by omega))) else (if h : i < 40257 then (if h : i < 40172 then checkRangeFast_sound ch2A_pe_chk_462 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_463 (by omega) (by omega)) else (if h : i < 40316 then checkRangeFast_sound ch2A_pe_chk_464 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_465 (by omega) (by omega))))
              else
                if h : i < 40638 then
                  (if h : i < 40511 then (if h : i < 40421 then checkRangeFast_sound ch2A_pe_chk_466 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_467 (by omega) (by omega)) else (if h : i < 40578 then checkRangeFast_sound ch2A_pe_chk_468 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_469 (by omega) (by omega)))
                else
                  (if h : i < 40776 then (if h : i < 40694 then checkRangeFast_sound ch2A_pe_chk_470 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_471 (by omega) (by omega)) else (if h : i < 40854 then checkRangeFast_sound ch2A_pe_chk_472 (by omega) (by omega) else (if h : i < 40946 then checkRangeFast_sound ch2A_pe_chk_473 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_474 (by omega) (by omega))))
        else
          if h : i < 45647 then
            if h : i < 43152 then
              if h : i < 41803 then
                (if h : i < 41336 then (if h : i < 41156 then (if h : i < 41074 then checkRangeFast_sound ch2A_pe_chk_475 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_476 (by omega) (by omega)) else (if h : i < 41224 then checkRangeFast_sound ch2A_pe_chk_477 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_478 (by omega) (by omega))) else (if h : i < 41543 then (if h : i < 41434 then checkRangeFast_sound ch2A_pe_chk_479 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_480 (by omega) (by omega)) else (if h : i < 41671 then checkRangeFast_sound ch2A_pe_chk_481 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_482 (by omega) (by omega))))
              else
                if h : i < 42494 then
                  (if h : i < 42205 then (if h : i < 42035 then checkRangeFast_sound ch2A_pe_chk_483 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_484 (by omega) (by omega)) else (if h : i < 42353 then checkRangeFast_sound ch2A_pe_chk_485 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_486 (by omega) (by omega)))
                else
                  (if h : i < 42761 then (if h : i < 42631 then checkRangeFast_sound ch2A_pe_chk_487 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_488 (by omega) (by omega)) else (if h : i < 42909 then checkRangeFast_sound ch2A_pe_chk_489 (by omega) (by omega) else (if h : i < 43025 then checkRangeFast_sound ch2A_pe_chk_490 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_491 (by omega) (by omega))))
            else
              if h : i < 44586 then
                (if h : i < 43986 then (if h : i < 43575 then (if h : i < 43294 then checkRangeFast_sound ch2A_pe_chk_492 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_493 (by omega) (by omega)) else (if h : i < 43817 then checkRangeFast_sound ch2A_pe_chk_494 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_495 (by omega) (by omega))) else (if h : i < 44290 then (if h : i < 44148 then checkRangeFast_sound ch2A_pe_chk_496 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_497 (by omega) (by omega)) else (if h : i < 44446 then checkRangeFast_sound ch2A_pe_chk_498 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_499 (by omega) (by omega))))
              else
                if h : i < 45089 then
                  (if h : i < 44849 then (if h : i < 44717 then checkRangeFast_sound ch2A_pe_chk_500 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_501 (by omega) (by omega)) else (if h : i < 44995 then checkRangeFast_sound ch2A_pe_chk_502 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_503 (by omega) (by omega)))
                else
                  (if h : i < 45327 then (if h : i < 45216 then checkRangeFast_sound ch2A_pe_chk_504 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_505 (by omega) (by omega)) else (if h : i < 45457 then checkRangeFast_sound ch2A_pe_chk_506 (by omega) (by omega) else (if h : i < 45573 then checkRangeFast_sound ch2A_pe_chk_507 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_508 (by omega) (by omega))))
          else
            if h : i < 47362 then
              if h : i < 46452 then
                (if h : i < 46079 then (if h : i < 45875 then (if h : i < 45776 then checkRangeFast_sound ch2A_pe_chk_509 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_510 (by omega) (by omega)) else (if h : i < 45968 then checkRangeFast_sound ch2A_pe_chk_511 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_512 (by omega) (by omega))) else (if h : i < 46285 then (if h : i < 46165 then checkRangeFast_sound ch2A_pe_chk_513 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_514 (by omega) (by omega)) else (if h : i < 46324 then checkRangeFast_sound ch2A_pe_chk_515 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_516 (by omega) (by omega))))
              else
                if h : i < 46849 then
                  (if h : i < 46633 then (if h : i < 46548 then checkRangeFast_sound ch2A_pe_chk_517 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_518 (by omega) (by omega)) else (if h : i < 46752 then checkRangeFast_sound ch2A_pe_chk_519 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_520 (by omega) (by omega)))
                else
                  (if h : i < 47062 then (if h : i < 46950 then checkRangeFast_sound ch2A_pe_chk_521 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_522 (by omega) (by omega)) else (if h : i < 47157 then checkRangeFast_sound ch2A_pe_chk_523 (by omega) (by omega) else (if h : i < 47239 then checkRangeFast_sound ch2A_pe_chk_524 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_525 (by omega) (by omega))))
            else
              if h : i < 48154 then
                (if h : i < 47773 then (if h : i < 47601 then (if h : i < 47478 then checkRangeFast_sound ch2A_pe_chk_526 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_527 (by omega) (by omega)) else (if h : i < 47687 then checkRangeFast_sound ch2A_pe_chk_528 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_529 (by omega) (by omega))) else (if h : i < 47935 then (if h : i < 47853 then checkRangeFast_sound ch2A_pe_chk_530 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_531 (by omega) (by omega)) else (if h : i < 48037 then checkRangeFast_sound ch2A_pe_chk_532 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_533 (by omega) (by omega))))
              else
                if h : i < 48614 then
                  (if h : i < 48388 then (if h : i < 48266 then checkRangeFast_sound ch2A_pe_chk_534 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_535 (by omega) (by omega)) else (if h : i < 48492 then checkRangeFast_sound ch2A_pe_chk_536 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_537 (by omega) (by omega)))
                else
                  (if h : i < 48834 then (if h : i < 48736 then checkRangeFast_sound ch2A_pe_chk_538 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_539 (by omega) (by omega)) else (if h : i < 48931 then checkRangeFast_sound ch2A_pe_chk_540 (by omega) (by omega) else (if h : i < 49020 then checkRangeFast_sound ch2A_pe_chk_541 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_542 (by omega) (by omega))))
  else
    if h : i < 75974 then
      if h : i < 60700 then
        if h : i < 53720 then
          if h : i < 51316 then
            if h : i < 50280 then
              if h : i < 49694 then
                (if h : i < 49430 then (if h : i < 49298 then (if h : i < 49197 then checkRangeFast_sound ch2A_pe_chk_543 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_544 (by omega) (by omega)) else (if h : i < 49344 then checkRangeFast_sound ch2A_pe_chk_545 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_546 (by omega) (by omega))) else (if h : i < 49578 then (if h : i < 49508 then checkRangeFast_sound ch2A_pe_chk_547 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_548 (by omega) (by omega)) else (if h : i < 49667 then checkRangeFast_sound ch2A_pe_chk_549 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_550 (by omega) (by omega))))
              else
                (if h : i < 50017 then (if h : i < 49873 then (if h : i < 49803 then checkRangeFast_sound ch2A_pe_chk_551 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_552 (by omega) (by omega)) else (if h : i < 49948 then checkRangeFast_sound ch2A_pe_chk_553 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_554 (by omega) (by omega))) else (if h : i < 50154 then (if h : i < 50049 then checkRangeFast_sound ch2A_pe_chk_555 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_556 (by omega) (by omega)) else (if h : i < 50222 then checkRangeFast_sound ch2A_pe_chk_557 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_558 (by omega) (by omega))))
            else
              if h : i < 50755 then
                (if h : i < 50533 then (if h : i < 50381 then (if h : i < 50358 then checkRangeFast_sound ch2A_pe_chk_559 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_560 (by omega) (by omega)) else (if h : i < 50476 then checkRangeFast_sound ch2A_pe_chk_561 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_562 (by omega) (by omega))) else (if h : i < 50695 then (if h : i < 50597 then checkRangeFast_sound ch2A_pe_chk_563 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_564 (by omega) (by omega)) else (if h : i < 50721 then checkRangeFast_sound ch2A_pe_chk_565 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_566 (by omega) (by omega))))
              else
                if h : i < 51051 then
                  (if h : i < 50910 then (if h : i < 50853 then checkRangeFast_sound ch2A_pe_chk_567 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_568 (by omega) (by omega)) else (if h : i < 50960 then checkRangeFast_sound ch2A_pe_chk_569 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_570 (by omega) (by omega)))
                else
                  (if h : i < 51115 then (if h : i < 51073 then checkRangeFast_sound ch2A_pe_chk_571 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_572 (by omega) (by omega)) else (if h : i < 51209 then checkRangeFast_sound ch2A_pe_chk_573 (by omega) (by omega) else (if h : i < 51267 then checkRangeFast_sound ch2A_pe_chk_574 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_575 (by omega) (by omega))))
          else
            if h : i < 52373 then
              if h : i < 51765 then
                (if h : i < 51555 then (if h : i < 51423 then (if h : i < 51403 then checkRangeFast_sound ch2A_pe_chk_576 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_577 (by omega) (by omega)) else (if h : i < 51486 then checkRangeFast_sound ch2A_pe_chk_578 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_579 (by omega) (by omega))) else (if h : i < 51671 then (if h : i < 51615 then checkRangeFast_sound ch2A_pe_chk_580 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_581 (by omega) (by omega)) else (if h : i < 51742 then checkRangeFast_sound ch2A_pe_chk_582 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_583 (by omega) (by omega))))
              else
                if h : i < 52062 then
                  (if h : i < 51926 then (if h : i < 51864 then checkRangeFast_sound ch2A_pe_chk_584 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_585 (by omega) (by omega)) else (if h : i < 51981 then checkRangeFast_sound ch2A_pe_chk_586 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_587 (by omega) (by omega)))
                else
                  (if h : i < 52184 then (if h : i < 52088 then checkRangeFast_sound ch2A_pe_chk_588 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_589 (by omega) (by omega)) else (if h : i < 52255 then checkRangeFast_sound ch2A_pe_chk_590 (by omega) (by omega) else (if h : i < 52328 then checkRangeFast_sound ch2A_pe_chk_591 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_592 (by omega) (by omega))))
            else
              if h : i < 52932 then
                (if h : i < 52642 then (if h : i < 52522 then (if h : i < 52455 then checkRangeFast_sound ch2A_pe_chk_593 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_594 (by omega) (by omega)) else (if h : i < 52603 then checkRangeFast_sound ch2A_pe_chk_595 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_596 (by omega) (by omega))) else (if h : i < 52800 then (if h : i < 52728 then checkRangeFast_sound ch2A_pe_chk_597 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_598 (by omega) (by omega)) else (if h : i < 52860 then checkRangeFast_sound ch2A_pe_chk_599 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_600 (by omega) (by omega))))
              else
                if h : i < 53175 then
                  (if h : i < 53057 then (if h : i < 52995 then checkRangeFast_sound ch2A_pe_chk_601 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_602 (by omega) (by omega)) else (if h : i < 53117 then checkRangeFast_sound ch2A_pe_chk_603 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_604 (by omega) (by omega)))
                else
                  (if h : i < 53342 then (if h : i < 53245 then checkRangeFast_sound ch2A_pe_chk_605 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_606 (by omega) (by omega)) else (if h : i < 53455 then checkRangeFast_sound ch2A_pe_chk_607 (by omega) (by omega) else (if h : i < 53593 then checkRangeFast_sound ch2A_pe_chk_608 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_609 (by omega) (by omega))))
        else
          if h : i < 57494 then
            if h : i < 55852 then
              if h : i < 54671 then
                (if h : i < 54216 then (if h : i < 53992 then (if h : i < 53861 then checkRangeFast_sound ch2A_pe_chk_610 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_611 (by omega) (by omega)) else (if h : i < 54079 then checkRangeFast_sound ch2A_pe_chk_612 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_613 (by omega) (by omega))) else (if h : i < 54445 then (if h : i < 54305 then checkRangeFast_sound ch2A_pe_chk_614 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_615 (by omega) (by omega)) else (if h : i < 54548 then checkRangeFast_sound ch2A_pe_chk_616 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_617 (by omega) (by omega))))
              else
                if h : i < 55199 then
                  (if h : i < 54980 then (if h : i < 54806 then checkRangeFast_sound ch2A_pe_chk_618 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_619 (by omega) (by omega)) else (if h : i < 55091 then checkRangeFast_sound ch2A_pe_chk_620 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_621 (by omega) (by omega)))
                else
                  (if h : i < 55490 then (if h : i < 55362 then checkRangeFast_sound ch2A_pe_chk_622 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_623 (by omega) (by omega)) else (if h : i < 55628 then checkRangeFast_sound ch2A_pe_chk_624 (by omega) (by omega) else (if h : i < 55760 then checkRangeFast_sound ch2A_pe_chk_625 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_626 (by omega) (by omega))))
            else
              if h : i < 56686 then
                (if h : i < 56343 then (if h : i < 56090 then (if h : i < 56002 then checkRangeFast_sound ch2A_pe_chk_627 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_628 (by omega) (by omega)) else (if h : i < 56228 then checkRangeFast_sound ch2A_pe_chk_629 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_630 (by omega) (by omega))) else (if h : i < 56531 then (if h : i < 56418 then checkRangeFast_sound ch2A_pe_chk_631 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_632 (by omega) (by omega)) else (if h : i < 56637 then checkRangeFast_sound ch2A_pe_chk_633 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_634 (by omega) (by omega))))
              else
                if h : i < 57073 then
                  (if h : i < 56905 then (if h : i < 56803 then checkRangeFast_sound ch2A_pe_chk_635 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_636 (by omega) (by omega)) else (if h : i < 56961 then checkRangeFast_sound ch2A_pe_chk_637 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_638 (by omega) (by omega)))
                else
                  (if h : i < 57230 then (if h : i < 57174 then checkRangeFast_sound ch2A_pe_chk_639 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_640 (by omega) (by omega)) else (if h : i < 57332 then checkRangeFast_sound ch2A_pe_chk_641 (by omega) (by omega) else (if h : i < 57407 then checkRangeFast_sound ch2A_pe_chk_642 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_643 (by omega) (by omega))))
          else
            if h : i < 58833 then
              if h : i < 58076 then
                (if h : i < 57785 then (if h : i < 57653 then (if h : i < 57567 then checkRangeFast_sound ch2A_pe_chk_644 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_645 (by omega) (by omega)) else (if h : i < 57743 then checkRangeFast_sound ch2A_pe_chk_646 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_647 (by omega) (by omega))) else (if h : i < 57951 then (if h : i < 57887 then checkRangeFast_sound ch2A_pe_chk_648 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_649 (by omega) (by omega)) else (if h : i < 58042 then checkRangeFast_sound ch2A_pe_chk_650 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_651 (by omega) (by omega))))
              else
                if h : i < 58407 then
                  (if h : i < 58246 then (if h : i < 58174 then checkRangeFast_sound ch2A_pe_chk_652 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_653 (by omega) (by omega)) else (if h : i < 58324 then checkRangeFast_sound ch2A_pe_chk_654 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_655 (by omega) (by omega)))
                else
                  (if h : i < 58572 then (if h : i < 58484 then checkRangeFast_sound ch2A_pe_chk_656 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_657 (by omega) (by omega)) else (if h : i < 58660 then checkRangeFast_sound ch2A_pe_chk_658 (by omega) (by omega) else (if h : i < 58751 then checkRangeFast_sound ch2A_pe_chk_659 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_660 (by omega) (by omega))))
            else
              if h : i < 59566 then
                (if h : i < 59181 then (if h : i < 59000 then (if h : i < 58914 then checkRangeFast_sound ch2A_pe_chk_661 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_662 (by omega) (by omega)) else (if h : i < 59084 then checkRangeFast_sound ch2A_pe_chk_663 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_664 (by omega) (by omega))) else (if h : i < 59334 then (if h : i < 59252 then checkRangeFast_sound ch2A_pe_chk_665 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_666 (by omega) (by omega)) else (if h : i < 59434 then checkRangeFast_sound ch2A_pe_chk_667 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_668 (by omega) (by omega))))
              else
                if h : i < 60112 then
                  (if h : i < 59811 then (if h : i < 59685 then checkRangeFast_sound ch2A_pe_chk_669 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_670 (by omega) (by omega)) else (if h : i < 59946 then checkRangeFast_sound ch2A_pe_chk_671 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_672 (by omega) (by omega)))
                else
                  (if h : i < 60346 then (if h : i < 60188 then checkRangeFast_sound ch2A_pe_chk_673 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_674 (by omega) (by omega)) else (if h : i < 60454 then checkRangeFast_sound ch2A_pe_chk_675 (by omega) (by omega) else (if h : i < 60580 then checkRangeFast_sound ch2A_pe_chk_676 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_677 (by omega) (by omega))))
      else
        if h : i < 68795 then
          if h : i < 65029 then
            if h : i < 63082 then
              if h : i < 61568 then
                (if h : i < 61104 then (if h : i < 60913 then (if h : i < 60781 then checkRangeFast_sound ch2A_pe_chk_678 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_679 (by omega) (by omega)) else (if h : i < 61026 then checkRangeFast_sound ch2A_pe_chk_680 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_681 (by omega) (by omega))) else (if h : i < 61349 then (if h : i < 61224 then checkRangeFast_sound ch2A_pe_chk_682 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_683 (by omega) (by omega)) else (if h : i < 61432 then checkRangeFast_sound ch2A_pe_chk_684 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_685 (by omega) (by omega))))
              else
                if h : i < 62353 then
                  (if h : i < 61961 then (if h : i < 61742 then checkRangeFast_sound ch2A_pe_chk_686 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_687 (by omega) (by omega)) else (if h : i < 62176 then checkRangeFast_sound ch2A_pe_chk_688 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_689 (by omega) (by omega)))
                else
                  (if h : i < 62674 then (if h : i < 62501 then checkRangeFast_sound ch2A_pe_chk_690 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_691 (by omega) (by omega)) else (if h : i < 62832 then checkRangeFast_sound ch2A_pe_chk_692 (by omega) (by omega) else (if h : i < 62941 then checkRangeFast_sound ch2A_pe_chk_693 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_694 (by omega) (by omega))))
            else
              if h : i < 64183 then
                (if h : i < 63686 then (if h : i < 63397 then (if h : i < 63206 then checkRangeFast_sound ch2A_pe_chk_695 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_696 (by omega) (by omega)) else (if h : i < 63569 then checkRangeFast_sound ch2A_pe_chk_697 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_698 (by omega) (by omega))) else (if h : i < 63923 then (if h : i < 63781 then checkRangeFast_sound ch2A_pe_chk_699 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_700 (by omega) (by omega)) else (if h : i < 64043 then checkRangeFast_sound ch2A_pe_chk_701 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_702 (by omega) (by omega))))
              else
                if h : i < 64599 then
                  (if h : i < 64384 then (if h : i < 64280 then checkRangeFast_sound ch2A_pe_chk_703 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_704 (by omega) (by omega)) else (if h : i < 64485 then checkRangeFast_sound ch2A_pe_chk_705 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_706 (by omega) (by omega)))
                else
                  (if h : i < 64772 then (if h : i < 64707 then checkRangeFast_sound ch2A_pe_chk_707 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_708 (by omega) (by omega)) else (if h : i < 64880 then checkRangeFast_sound ch2A_pe_chk_709 (by omega) (by omega) else (if h : i < 64959 then checkRangeFast_sound ch2A_pe_chk_710 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_711 (by omega) (by omega))))
          else
            if h : i < 66909 then
              if h : i < 66007 then
                (if h : i < 65559 then (if h : i < 65228 then (if h : i < 65133 then checkRangeFast_sound ch2A_pe_chk_712 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_713 (by omega) (by omega)) else (if h : i < 65394 then checkRangeFast_sound ch2A_pe_chk_714 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_715 (by omega) (by omega))) else (if h : i < 65792 then (if h : i < 65674 then checkRangeFast_sound ch2A_pe_chk_716 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_717 (by omega) (by omega)) else (if h : i < 65900 then checkRangeFast_sound ch2A_pe_chk_718 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_719 (by omega) (by omega))))
              else
                if h : i < 66435 then
                  (if h : i < 66226 then (if h : i < 66098 then checkRangeFast_sound ch2A_pe_chk_720 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_721 (by omega) (by omega)) else (if h : i < 66325 then checkRangeFast_sound ch2A_pe_chk_722 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_723 (by omega) (by omega)))
                else
                  (if h : i < 66623 then (if h : i < 66541 then checkRangeFast_sound ch2A_pe_chk_724 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_725 (by omega) (by omega)) else (if h : i < 66749 then checkRangeFast_sound ch2A_pe_chk_726 (by omega) (by omega) else (if h : i < 66825 then checkRangeFast_sound ch2A_pe_chk_727 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_728 (by omega) (by omega))))
            else
              if h : i < 67890 then
                (if h : i < 67391 then (if h : i < 67147 then (if h : i < 67024 then checkRangeFast_sound ch2A_pe_chk_729 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_730 (by omega) (by omega)) else (if h : i < 67260 then checkRangeFast_sound ch2A_pe_chk_731 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_732 (by omega) (by omega))) else (if h : i < 67644 then (if h : i < 67490 then checkRangeFast_sound ch2A_pe_chk_733 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_734 (by omega) (by omega)) else (if h : i < 67750 then checkRangeFast_sound ch2A_pe_chk_735 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_736 (by omega) (by omega))))
              else
                if h : i < 68296 then
                  (if h : i < 68107 then (if h : i < 68002 then checkRangeFast_sound ch2A_pe_chk_737 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_738 (by omega) (by omega)) else (if h : i < 68215 then checkRangeFast_sound ch2A_pe_chk_739 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_740 (by omega) (by omega)))
                else
                  (if h : i < 68509 then (if h : i < 68415 then checkRangeFast_sound ch2A_pe_chk_741 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_742 (by omega) (by omega)) else (if h : i < 68580 then checkRangeFast_sound ch2A_pe_chk_743 (by omega) (by omega) else (if h : i < 68687 then checkRangeFast_sound ch2A_pe_chk_744 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_745 (by omega) (by omega))))
        else
          if h : i < 72283 then
            if h : i < 70616 then
              if h : i < 69775 then
                (if h : i < 69310 then (if h : i < 69087 then (if h : i < 68951 then checkRangeFast_sound ch2A_pe_chk_746 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_747 (by omega) (by omega)) else (if h : i < 69196 then checkRangeFast_sound ch2A_pe_chk_748 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_749 (by omega) (by omega))) else (if h : i < 69597 then (if h : i < 69475 then checkRangeFast_sound ch2A_pe_chk_750 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_751 (by omega) (by omega)) else (if h : i < 69695 then checkRangeFast_sound ch2A_pe_chk_752 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_753 (by omega) (by omega))))
              else
                if h : i < 70171 then
                  (if h : i < 69975 then (if h : i < 69864 then checkRangeFast_sound ch2A_pe_chk_754 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_755 (by omega) (by omega)) else (if h : i < 70036 then checkRangeFast_sound ch2A_pe_chk_756 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_757 (by omega) (by omega)))
                else
                  (if h : i < 70361 then (if h : i < 70261 then checkRangeFast_sound ch2A_pe_chk_758 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_759 (by omega) (by omega)) else (if h : i < 70446 then checkRangeFast_sound ch2A_pe_chk_760 (by omega) (by omega) else (if h : i < 70510 then checkRangeFast_sound ch2A_pe_chk_761 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_762 (by omega) (by omega))))
            else
              if h : i < 71401 then
                (if h : i < 70964 then (if h : i < 70774 then (if h : i < 70718 then checkRangeFast_sound ch2A_pe_chk_763 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_764 (by omega) (by omega)) else (if h : i < 70886 then checkRangeFast_sound ch2A_pe_chk_765 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_766 (by omega) (by omega))) else (if h : i < 71249 then (if h : i < 71057 then checkRangeFast_sound ch2A_pe_chk_767 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_768 (by omega) (by omega)) else (if h : i < 71319 then checkRangeFast_sound ch2A_pe_chk_769 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_770 (by omega) (by omega))))
              else
                if h : i < 71780 then
                  (if h : i < 71578 then (if h : i < 71469 then checkRangeFast_sound ch2A_pe_chk_771 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_772 (by omega) (by omega)) else (if h : i < 71638 then checkRangeFast_sound ch2A_pe_chk_773 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_774 (by omega) (by omega)))
                else
                  (if h : i < 71990 then (if h : i < 71881 then checkRangeFast_sound ch2A_pe_chk_775 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_776 (by omega) (by omega)) else (if h : i < 72093 then checkRangeFast_sound ch2A_pe_chk_777 (by omega) (by omega) else (if h : i < 72172 then checkRangeFast_sound ch2A_pe_chk_778 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_779 (by omega) (by omega))))
          else
            if h : i < 74278 then
              if h : i < 73294 then
                (if h : i < 72846 then (if h : i < 72508 then (if h : i < 72374 then checkRangeFast_sound ch2A_pe_chk_780 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_781 (by omega) (by omega)) else (if h : i < 72617 then checkRangeFast_sound ch2A_pe_chk_782 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_783 (by omega) (by omega))) else (if h : i < 73087 then (if h : i < 72967 then checkRangeFast_sound ch2A_pe_chk_784 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_785 (by omega) (by omega)) else (if h : i < 73200 then checkRangeFast_sound ch2A_pe_chk_786 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_787 (by omega) (by omega))))
              else
                if h : i < 73655 then
                  (if h : i < 73483 then (if h : i < 73396 then checkRangeFast_sound ch2A_pe_chk_788 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_789 (by omega) (by omega)) else (if h : i < 73561 then checkRangeFast_sound ch2A_pe_chk_790 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_791 (by omega) (by omega)))
                else
                  (if h : i < 73837 then (if h : i < 73723 then checkRangeFast_sound ch2A_pe_chk_792 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_793 (by omega) (by omega)) else (if h : i < 73945 then checkRangeFast_sound ch2A_pe_chk_794 (by omega) (by omega) else (if h : i < 74149 then checkRangeFast_sound ch2A_pe_chk_795 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_796 (by omega) (by omega))))
            else
              if h : i < 75212 then
                (if h : i < 74733 then (if h : i < 74542 then (if h : i < 74389 then checkRangeFast_sound ch2A_pe_chk_797 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_798 (by omega) (by omega)) else (if h : i < 74642 then checkRangeFast_sound ch2A_pe_chk_799 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_800 (by omega) (by omega))) else (if h : i < 74982 then (if h : i < 74869 then checkRangeFast_sound ch2A_pe_chk_801 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_802 (by omega) (by omega)) else (if h : i < 75092 then checkRangeFast_sound ch2A_pe_chk_803 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_804 (by omega) (by omega))))
              else
                if h : i < 75566 then
                  (if h : i < 75423 then (if h : i < 75369 then checkRangeFast_sound ch2A_pe_chk_805 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_806 (by omega) (by omega)) else (if h : i < 75495 then checkRangeFast_sound ch2A_pe_chk_807 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_808 (by omega) (by omega)))
                else
                  (if h : i < 75700 then (if h : i < 75655 then checkRangeFast_sound ch2A_pe_chk_809 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_810 (by omega) (by omega)) else (if h : i < 75817 then checkRangeFast_sound ch2A_pe_chk_811 (by omega) (by omega) else (if h : i < 75905 then checkRangeFast_sound ch2A_pe_chk_812 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_813 (by omega) (by omega))))
    else
      if h : i < 90942 then
        if h : i < 83108 then
          if h : i < 79476 then
            if h : i < 78089 then
              if h : i < 76674 then
                (if h : i < 76321 then (if h : i < 76158 then (if h : i < 76070 then checkRangeFast_sound ch2A_pe_chk_814 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_815 (by omega) (by omega)) else (if h : i < 76231 then checkRangeFast_sound ch2A_pe_chk_816 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_817 (by omega) (by omega))) else (if h : i < 76500 then (if h : i < 76403 then checkRangeFast_sound ch2A_pe_chk_818 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_819 (by omega) (by omega)) else (if h : i < 76593 then checkRangeFast_sound ch2A_pe_chk_820 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_821 (by omega) (by omega))))
              else
                if h : i < 77302 then
                  (if h : i < 76998 then (if h : i < 76871 then checkRangeFast_sound ch2A_pe_chk_822 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_823 (by omega) (by omega)) else (if h : i < 77151 then checkRangeFast_sound ch2A_pe_chk_824 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_825 (by omega) (by omega)))
                else
                  (if h : i < 77548 then (if h : i < 77436 then checkRangeFast_sound ch2A_pe_chk_826 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_827 (by omega) (by omega)) else (if h : i < 77715 then checkRangeFast_sound ch2A_pe_chk_828 (by omega) (by omega) else (if h : i < 77851 then checkRangeFast_sound ch2A_pe_chk_829 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_830 (by omega) (by omega))))
            else
              if h : i < 78582 then
                (if h : i < 78311 then (if h : i < 78182 then (if h : i < 78138 then checkRangeFast_sound ch2A_pe_chk_831 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_832 (by omega) (by omega)) else (if h : i < 78241 then checkRangeFast_sound ch2A_pe_chk_833 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_834 (by omega) (by omega))) else (if h : i < 78442 then (if h : i < 78364 then checkRangeFast_sound ch2A_pe_chk_835 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_836 (by omega) (by omega)) else (if h : i < 78526 then checkRangeFast_sound ch2A_pe_chk_837 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_838 (by omega) (by omega))))
              else
                if h : i < 78870 then
                  (if h : i < 78736 then (if h : i < 78665 then checkRangeFast_sound ch2A_pe_chk_839 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_840 (by omega) (by omega)) else (if h : i < 78801 then checkRangeFast_sound ch2A_pe_chk_841 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_842 (by omega) (by omega)))
                else
                  (if h : i < 79013 then (if h : i < 78931 then checkRangeFast_sound ch2A_pe_chk_843 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_844 (by omega) (by omega)) else (if h : i < 79136 then checkRangeFast_sound ch2A_pe_chk_845 (by omega) (by omega) else (if h : i < 79344 then checkRangeFast_sound ch2A_pe_chk_846 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_847 (by omega) (by omega))))
          else
            if h : i < 81519 then
              if h : i < 80596 then
                (if h : i < 80131 then (if h : i < 79833 then (if h : i < 79618 then checkRangeFast_sound ch2A_pe_chk_848 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_849 (by omega) (by omega)) else (if h : i < 80000 then checkRangeFast_sound ch2A_pe_chk_850 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_851 (by omega) (by omega))) else (if h : i < 80409 then (if h : i < 80295 then checkRangeFast_sound ch2A_pe_chk_852 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_853 (by omega) (by omega)) else (if h : i < 80497 then checkRangeFast_sound ch2A_pe_chk_854 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_855 (by omega) (by omega))))
              else
                if h : i < 81024 then
                  (if h : i < 80838 then (if h : i < 80774 then checkRangeFast_sound ch2A_pe_chk_856 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_857 (by omega) (by omega)) else (if h : i < 80919 then checkRangeFast_sound ch2A_pe_chk_858 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_859 (by omega) (by omega)))
                else
                  (if h : i < 81221 then (if h : i < 81135 then checkRangeFast_sound ch2A_pe_chk_860 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_861 (by omega) (by omega)) else (if h : i < 81310 then checkRangeFast_sound ch2A_pe_chk_862 (by omega) (by omega) else (if h : i < 81405 then checkRangeFast_sound ch2A_pe_chk_863 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_864 (by omega) (by omega))))
            else
              if h : i < 82346 then
                (if h : i < 81955 then (if h : i < 81773 then (if h : i < 81676 then checkRangeFast_sound ch2A_pe_chk_865 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_866 (by omega) (by omega)) else (if h : i < 81869 then checkRangeFast_sound ch2A_pe_chk_867 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_868 (by omega) (by omega))) else (if h : i < 82172 then (if h : i < 82087 then checkRangeFast_sound ch2A_pe_chk_869 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_870 (by omega) (by omega)) else (if h : i < 82253 then checkRangeFast_sound ch2A_pe_chk_871 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_872 (by omega) (by omega))))
              else
                if h : i < 82642 then
                  (if h : i < 82495 then (if h : i < 82434 then checkRangeFast_sound ch2A_pe_chk_873 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_874 (by omega) (by omega)) else (if h : i < 82572 then checkRangeFast_sound ch2A_pe_chk_875 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_876 (by omega) (by omega)))
                else
                  (if h : i < 82829 then (if h : i < 82747 then checkRangeFast_sound ch2A_pe_chk_877 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_878 (by omega) (by omega)) else (if h : i < 82931 then checkRangeFast_sound ch2A_pe_chk_879 (by omega) (by omega) else (if h : i < 82986 then checkRangeFast_sound ch2A_pe_chk_880 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_881 (by omega) (by omega))))
        else
          if h : i < 87201 then
            if h : i < 85181 then
              if h : i < 84014 then
                (if h : i < 83436 then (if h : i < 83266 then (if h : i < 83195 then checkRangeFast_sound ch2A_pe_chk_882 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_883 (by omega) (by omega)) else (if h : i < 83356 then checkRangeFast_sound ch2A_pe_chk_884 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_885 (by omega) (by omega))) else (if h : i < 83757 then (if h : i < 83568 then checkRangeFast_sound ch2A_pe_chk_886 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_887 (by omega) (by omega)) else (if h : i < 83887 then checkRangeFast_sound ch2A_pe_chk_888 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_889 (by omega) (by omega))))
              else
                if h : i < 84541 then
                  (if h : i < 84270 then (if h : i < 84153 then checkRangeFast_sound ch2A_pe_chk_890 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_891 (by omega) (by omega)) else (if h : i < 84426 then checkRangeFast_sound ch2A_pe_chk_892 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_893 (by omega) (by omega)))
                else
                  (if h : i < 84832 then (if h : i < 84667 then checkRangeFast_sound ch2A_pe_chk_894 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_895 (by omega) (by omega)) else (if h : i < 84928 then checkRangeFast_sound ch2A_pe_chk_896 (by omega) (by omega) else (if h : i < 85052 then checkRangeFast_sound ch2A_pe_chk_897 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_898 (by omega) (by omega))))
            else
              if h : i < 86180 then
                (if h : i < 85647 then (if h : i < 85425 then (if h : i < 85306 then checkRangeFast_sound ch2A_pe_chk_899 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_900 (by omega) (by omega)) else (if h : i < 85542 then checkRangeFast_sound ch2A_pe_chk_901 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_902 (by omega) (by omega))) else (if h : i < 85906 then (if h : i < 85764 then checkRangeFast_sound ch2A_pe_chk_903 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_904 (by omega) (by omega)) else (if h : i < 86068 then checkRangeFast_sound ch2A_pe_chk_905 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_906 (by omega) (by omega))))
              else
                if h : i < 86655 then
                  (if h : i < 86437 then (if h : i < 86320 then checkRangeFast_sound ch2A_pe_chk_907 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_908 (by omega) (by omega)) else (if h : i < 86543 then checkRangeFast_sound ch2A_pe_chk_909 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_910 (by omega) (by omega)))
                else
                  (if h : i < 86842 then (if h : i < 86743 then checkRangeFast_sound ch2A_pe_chk_911 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_912 (by omega) (by omega)) else (if h : i < 86989 then checkRangeFast_sound ch2A_pe_chk_913 (by omega) (by omega) else (if h : i < 87111 then checkRangeFast_sound ch2A_pe_chk_914 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_915 (by omega) (by omega))))
          else
            if h : i < 89167 then
              if h : i < 88136 then
                (if h : i < 87647 then (if h : i < 87405 then (if h : i < 87309 then checkRangeFast_sound ch2A_pe_chk_916 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_917 (by omega) (by omega)) else (if h : i < 87553 then checkRangeFast_sound ch2A_pe_chk_918 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_919 (by omega) (by omega))) else (if h : i < 87868 then (if h : i < 87765 then checkRangeFast_sound ch2A_pe_chk_920 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_921 (by omega) (by omega)) else (if h : i < 87982 then checkRangeFast_sound ch2A_pe_chk_922 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_923 (by omega) (by omega))))
              else
                if h : i < 88590 then
                  (if h : i < 88389 then (if h : i < 88296 then checkRangeFast_sound ch2A_pe_chk_924 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_925 (by omega) (by omega)) else (if h : i < 88498 then checkRangeFast_sound ch2A_pe_chk_926 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_927 (by omega) (by omega)))
                else
                  (if h : i < 88841 then (if h : i < 88732 then checkRangeFast_sound ch2A_pe_chk_928 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_929 (by omega) (by omega)) else (if h : i < 88943 then checkRangeFast_sound ch2A_pe_chk_930 (by omega) (by omega) else (if h : i < 89059 then checkRangeFast_sound ch2A_pe_chk_931 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_932 (by omega) (by omega))))
            else
              if h : i < 90003 then
                (if h : i < 89651 then (if h : i < 89482 then (if h : i < 89341 then checkRangeFast_sound ch2A_pe_chk_933 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_934 (by omega) (by omega)) else (if h : i < 89561 then checkRangeFast_sound ch2A_pe_chk_935 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_936 (by omega) (by omega))) else (if h : i < 89822 then (if h : i < 89740 then checkRangeFast_sound ch2A_pe_chk_937 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_938 (by omega) (by omega)) else (if h : i < 89919 then checkRangeFast_sound ch2A_pe_chk_939 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_940 (by omega) (by omega))))
              else
                if h : i < 90441 then
                  (if h : i < 90252 then (if h : i < 90137 then checkRangeFast_sound ch2A_pe_chk_941 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_942 (by omega) (by omega)) else (if h : i < 90339 then checkRangeFast_sound ch2A_pe_chk_943 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_944 (by omega) (by omega)))
                else
                  (if h : i < 90644 then (if h : i < 90521 then checkRangeFast_sound ch2A_pe_chk_945 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_946 (by omega) (by omega)) else (if h : i < 90725 then checkRangeFast_sound ch2A_pe_chk_947 (by omega) (by omega) else (if h : i < 90850 then checkRangeFast_sound ch2A_pe_chk_948 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_949 (by omega) (by omega))))
      else
        if h : i < 98528 then
          if h : i < 94840 then
            if h : i < 92984 then
              if h : i < 91955 then
                (if h : i < 91493 then (if h : i < 91198 then (if h : i < 91066 then checkRangeFast_sound ch2A_pe_chk_950 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_951 (by omega) (by omega)) else (if h : i < 91362 then checkRangeFast_sound ch2A_pe_chk_952 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_953 (by omega) (by omega))) else (if h : i < 91718 then (if h : i < 91600 then checkRangeFast_sound ch2A_pe_chk_954 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_955 (by omega) (by omega)) else (if h : i < 91816 then checkRangeFast_sound ch2A_pe_chk_956 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_957 (by omega) (by omega))))
              else
                if h : i < 92353 then
                  (if h : i < 92148 then (if h : i < 92044 then checkRangeFast_sound ch2A_pe_chk_958 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_959 (by omega) (by omega)) else (if h : i < 92241 then checkRangeFast_sound ch2A_pe_chk_960 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_961 (by omega) (by omega)))
                else
                  (if h : i < 92660 then (if h : i < 92470 then checkRangeFast_sound ch2A_pe_chk_962 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_963 (by omega) (by omega)) else (if h : i < 92755 then checkRangeFast_sound ch2A_pe_chk_964 (by omega) (by omega) else (if h : i < 92859 then checkRangeFast_sound ch2A_pe_chk_965 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_966 (by omega) (by omega))))
            else
              if h : i < 93996 then
                (if h : i < 93484 then (if h : i < 93241 then (if h : i < 93100 then checkRangeFast_sound ch2A_pe_chk_967 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_968 (by omega) (by omega)) else (if h : i < 93368 then checkRangeFast_sound ch2A_pe_chk_969 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_970 (by omega) (by omega))) else (if h : i < 93837 then (if h : i < 93658 then checkRangeFast_sound ch2A_pe_chk_971 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_972 (by omega) (by omega)) else (if h : i < 93914 then checkRangeFast_sound ch2A_pe_chk_973 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_974 (by omega) (by omega))))
              else
                if h : i < 94345 then
                  (if h : i < 94169 then (if h : i < 94056 then checkRangeFast_sound ch2A_pe_chk_975 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_976 (by omega) (by omega)) else (if h : i < 94240 then checkRangeFast_sound ch2A_pe_chk_977 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_978 (by omega) (by omega)))
                else
                  (if h : i < 94511 then (if h : i < 94426 then checkRangeFast_sound ch2A_pe_chk_979 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_980 (by omega) (by omega)) else (if h : i < 94645 then checkRangeFast_sound ch2A_pe_chk_981 (by omega) (by omega) else (if h : i < 94741 then checkRangeFast_sound ch2A_pe_chk_982 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_983 (by omega) (by omega))))
          else
            if h : i < 96743 then
              if h : i < 95735 then
                (if h : i < 95247 then (if h : i < 95064 then (if h : i < 94931 then checkRangeFast_sound ch2A_pe_chk_984 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_985 (by omega) (by omega)) else (if h : i < 95168 then checkRangeFast_sound ch2A_pe_chk_986 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_987 (by omega) (by omega))) else (if h : i < 95480 then (if h : i < 95374 then checkRangeFast_sound ch2A_pe_chk_988 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_989 (by omega) (by omega)) else (if h : i < 95642 then checkRangeFast_sound ch2A_pe_chk_990 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_991 (by omega) (by omega))))
              else
                if h : i < 96135 then
                  (if h : i < 95947 then (if h : i < 95827 then checkRangeFast_sound ch2A_pe_chk_992 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_993 (by omega) (by omega)) else (if h : i < 96039 then checkRangeFast_sound ch2A_pe_chk_994 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_995 (by omega) (by omega)))
                else
                  (if h : i < 96312 then (if h : i < 96237 then checkRangeFast_sound ch2A_pe_chk_996 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_997 (by omega) (by omega)) else (if h : i < 96441 then checkRangeFast_sound ch2A_pe_chk_998 (by omega) (by omega) else (if h : i < 96571 then checkRangeFast_sound ch2A_pe_chk_999 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1000 (by omega) (by omega))))
            else
              if h : i < 97543 then
                (if h : i < 97133 then (if h : i < 96913 then (if h : i < 96824 then checkRangeFast_sound ch2A_pe_chk_1001 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1002 (by omega) (by omega)) else (if h : i < 97029 then checkRangeFast_sound ch2A_pe_chk_1003 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1004 (by omega) (by omega))) else (if h : i < 97342 then (if h : i < 97241 then checkRangeFast_sound ch2A_pe_chk_1005 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1006 (by omega) (by omega)) else (if h : i < 97448 then checkRangeFast_sound ch2A_pe_chk_1007 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1008 (by omega) (by omega))))
              else
                if h : i < 98055 then
                  (if h : i < 97816 then (if h : i < 97653 then checkRangeFast_sound ch2A_pe_chk_1009 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1010 (by omega) (by omega)) else (if h : i < 97974 then checkRangeFast_sound ch2A_pe_chk_1011 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1012 (by omega) (by omega)))
                else
                  (if h : i < 98268 then (if h : i < 98160 then checkRangeFast_sound ch2A_pe_chk_1013 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1014 (by omega) (by omega)) else (if h : i < 98356 then checkRangeFast_sound ch2A_pe_chk_1015 (by omega) (by omega) else (if h : i < 98459 then checkRangeFast_sound ch2A_pe_chk_1016 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1017 (by omega) (by omega))))
        else
          if h : i < 101957 then
            if h : i < 100169 then
              if h : i < 99358 then
                (if h : i < 98900 then (if h : i < 98719 then (if h : i < 98614 then checkRangeFast_sound ch2A_pe_chk_1018 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1019 (by omega) (by omega)) else (if h : i < 98813 then checkRangeFast_sound ch2A_pe_chk_1020 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1021 (by omega) (by omega))) else (if h : i < 99091 then (if h : i < 98985 then checkRangeFast_sound ch2A_pe_chk_1022 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1023 (by omega) (by omega)) else (if h : i < 99207 then checkRangeFast_sound ch2A_pe_chk_1024 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1025 (by omega) (by omega))))
              else
                if h : i < 99700 then
                  (if h : i < 99528 then (if h : i < 99439 then checkRangeFast_sound ch2A_pe_chk_1026 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1027 (by omega) (by omega)) else (if h : i < 99628 then checkRangeFast_sound ch2A_pe_chk_1028 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1029 (by omega) (by omega)))
                else
                  (if h : i < 99876 then (if h : i < 99776 then checkRangeFast_sound ch2A_pe_chk_1030 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1031 (by omega) (by omega)) else (if h : i < 99982 then checkRangeFast_sound ch2A_pe_chk_1032 (by omega) (by omega) else (if h : i < 100074 then checkRangeFast_sound ch2A_pe_chk_1033 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1034 (by omega) (by omega))))
            else
              if h : i < 101094 then
                (if h : i < 100610 then (if h : i < 100393 then (if h : i < 100249 then checkRangeFast_sound ch2A_pe_chk_1035 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1036 (by omega) (by omega)) else (if h : i < 100477 then checkRangeFast_sound ch2A_pe_chk_1037 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1038 (by omega) (by omega))) else (if h : i < 100827 then (if h : i < 100699 then checkRangeFast_sound ch2A_pe_chk_1039 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1040 (by omega) (by omega)) else (if h : i < 100964 then checkRangeFast_sound ch2A_pe_chk_1041 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1042 (by omega) (by omega))))
              else
                if h : i < 101481 then
                  (if h : i < 101317 then (if h : i < 101240 then checkRangeFast_sound ch2A_pe_chk_1043 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1044 (by omega) (by omega)) else (if h : i < 101397 then checkRangeFast_sound ch2A_pe_chk_1045 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1046 (by omega) (by omega)))
                else
                  (if h : i < 101722 then (if h : i < 101578 then checkRangeFast_sound ch2A_pe_chk_1047 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1048 (by omega) (by omega)) else (if h : i < 101797 then checkRangeFast_sound ch2A_pe_chk_1049 (by omega) (by omega) else (if h : i < 101878 then checkRangeFast_sound ch2A_pe_chk_1050 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1051 (by omega) (by omega))))
          else
            if h : i < 103226 then
              if h : i < 102622 then
                (if h : i < 102279 then (if h : i < 102116 then (if h : i < 102017 then checkRangeFast_sound ch2A_pe_chk_1052 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1053 (by omega) (by omega)) else (if h : i < 102174 then checkRangeFast_sound ch2A_pe_chk_1054 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1055 (by omega) (by omega))) else (if h : i < 102439 then (if h : i < 102361 then checkRangeFast_sound ch2A_pe_chk_1056 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1057 (by omega) (by omega)) else (if h : i < 102521 then checkRangeFast_sound ch2A_pe_chk_1058 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1059 (by omega) (by omega))))
              else
                if h : i < 102884 then
                  (if h : i < 102765 then (if h : i < 102702 then checkRangeFast_sound ch2A_pe_chk_1060 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1061 (by omega) (by omega)) else (if h : i < 102830 then checkRangeFast_sound ch2A_pe_chk_1062 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1063 (by omega) (by omega)))
                else
                  (if h : i < 103028 then (if h : i < 102943 then checkRangeFast_sound ch2A_pe_chk_1064 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1065 (by omega) (by omega)) else (if h : i < 103085 then checkRangeFast_sound ch2A_pe_chk_1066 (by omega) (by omega) else (if h : i < 103162 then checkRangeFast_sound ch2A_pe_chk_1067 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1068 (by omega) (by omega))))
            else
              if h : i < 104033 then
                (if h : i < 103616 then (if h : i < 103411 then (if h : i < 103329 then checkRangeFast_sound ch2A_pe_chk_1069 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1070 (by omega) (by omega)) else (if h : i < 103531 then checkRangeFast_sound ch2A_pe_chk_1071 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1072 (by omega) (by omega))) else (if h : i < 103811 then (if h : i < 103721 then checkRangeFast_sound ch2A_pe_chk_1073 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1074 (by omega) (by omega)) else (if h : i < 103912 then checkRangeFast_sound ch2A_pe_chk_1075 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1076 (by omega) (by omega))))
              else
                if h : i < 104809 then
                  (if h : i < 104495 then (if h : i < 104286 then checkRangeFast_sound ch2A_pe_chk_1077 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1078 (by omega) (by omega)) else (if h : i < 104713 then checkRangeFast_sound ch2A_pe_chk_1079 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1080 (by omega) (by omega)))
                else
                  (if h : i < 105040 then (if h : i < 104900 then checkRangeFast_sound ch2A_pe_chk_1081 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1082 (by omega) (by omega)) else (if h : i < 105139 then checkRangeFast_sound ch2A_pe_chk_1083 (by omega) (by omega) else (if h : i < 105239 then checkRangeFast_sound ch2A_pe_chk_1084 (by omega) (by omega) else checkRangeFast_sound ch2A_pe_chk_1085 (by omega) (by omega))))

private theorem ch2A_node_all : ∀ i < 1000964, (ch2A_checkNodeAll) i = true := fun i hi =>
  if h : i < 364886 then
    if h : i < 121139 then
      if h : i < 40439 then
        if h : i < 20114 then
          if h : i < 9537 then
            if h : i < 4728 then
              if h : i < 2107 then
                (if h : i < 813 then (if h : i < 402 then checkRangeFast_sound ch2A_node_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_1 (by omega) (by omega)) else (if h : i < 1253 then checkRangeFast_sound ch2A_node_chk_2 (by omega) (by omega) else (if h : i < 1677 then checkRangeFast_sound ch2A_node_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_4 (by omega) (by omega))))
              else
                (if h : i < 3418 then (if h : i < 2553 then checkRangeFast_sound ch2A_node_chk_5 (by omega) (by omega) else (if h : i < 2979 then checkRangeFast_sound ch2A_node_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_7 (by omega) (by omega))) else (if h : i < 3866 then checkRangeFast_sound ch2A_node_chk_8 (by omega) (by omega) else (if h : i < 4269 then checkRangeFast_sound ch2A_node_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_10 (by omega) (by omega))))
            else
              if h : i < 6916 then
                (if h : i < 5590 then (if h : i < 5175 then checkRangeFast_sound ch2A_node_chk_11 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_12 (by omega) (by omega)) else (if h : i < 6037 then checkRangeFast_sound ch2A_node_chk_13 (by omega) (by omega) else (if h : i < 6492 then checkRangeFast_sound ch2A_node_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_15 (by omega) (by omega))))
              else
                (if h : i < 8224 then (if h : i < 7354 then checkRangeFast_sound ch2A_node_chk_16 (by omega) (by omega) else (if h : i < 7797 then checkRangeFast_sound ch2A_node_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_18 (by omega) (by omega))) else (if h : i < 8676 then checkRangeFast_sound ch2A_node_chk_19 (by omega) (by omega) else (if h : i < 9081 then checkRangeFast_sound ch2A_node_chk_20 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_21 (by omega) (by omega))))
          else
            if h : i < 14566 then
              if h : i < 11806 then
                (if h : i < 10391 then (if h : i < 9978 then checkRangeFast_sound ch2A_node_chk_22 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_23 (by omega) (by omega)) else (if h : i < 10843 then checkRangeFast_sound ch2A_node_chk_24 (by omega) (by omega) else (if h : i < 11327 then checkRangeFast_sound ch2A_node_chk_25 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_26 (by omega) (by omega))))
              else
                (if h : i < 13308 then (if h : i < 12466 then checkRangeFast_sound ch2A_node_chk_27 (by omega) (by omega) else (if h : i < 12887 then checkRangeFast_sound ch2A_node_chk_28 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_29 (by omega) (by omega))) else (if h : i < 13737 then checkRangeFast_sound ch2A_node_chk_30 (by omega) (by omega) else (if h : i < 14150 then checkRangeFast_sound ch2A_node_chk_31 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_32 (by omega) (by omega))))
            else
              if h : i < 17611 then
                (if h : i < 15421 then (if h : i < 14999 then checkRangeFast_sound ch2A_node_chk_33 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_34 (by omega) (by omega)) else (if h : i < 15941 then checkRangeFast_sound ch2A_node_chk_35 (by omega) (by omega) else (if h : i < 16963 then checkRangeFast_sound ch2A_node_chk_36 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_37 (by omega) (by omega))))
              else
                (if h : i < 18841 then (if h : i < 18025 then checkRangeFast_sound ch2A_node_chk_38 (by omega) (by omega) else (if h : i < 18447 then checkRangeFast_sound ch2A_node_chk_39 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_40 (by omega) (by omega))) else (if h : i < 19284 then checkRangeFast_sound ch2A_node_chk_41 (by omega) (by omega) else (if h : i < 19711 then checkRangeFast_sound ch2A_node_chk_42 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_43 (by omega) (by omega))))
        else
          if h : i < 29748 then
            if h : i < 24778 then
              if h : i < 22218 then
                (if h : i < 20985 then (if h : i < 20550 then checkRangeFast_sound ch2A_node_chk_44 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_45 (by omega) (by omega)) else (if h : i < 21393 then checkRangeFast_sound ch2A_node_chk_46 (by omega) (by omega) else (if h : i < 21830 then checkRangeFast_sound ch2A_node_chk_47 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_48 (by omega) (by omega))))
              else
                (if h : i < 23503 then (if h : i < 22662 then checkRangeFast_sound ch2A_node_chk_49 (by omega) (by omega) else (if h : i < 23100 then checkRangeFast_sound ch2A_node_chk_50 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_51 (by omega) (by omega))) else (if h : i < 23932 then checkRangeFast_sound ch2A_node_chk_52 (by omega) (by omega) else (if h : i < 24357 then checkRangeFast_sound ch2A_node_chk_53 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_54 (by omega) (by omega))))
            else
              if h : i < 26889 then
                (if h : i < 25598 then (if h : i < 25205 then checkRangeFast_sound ch2A_node_chk_55 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_56 (by omega) (by omega)) else (if h : i < 26036 then checkRangeFast_sound ch2A_node_chk_57 (by omega) (by omega) else (if h : i < 26479 then checkRangeFast_sound ch2A_node_chk_58 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_59 (by omega) (by omega))))
              else
                (if h : i < 28158 then (if h : i < 27321 then checkRangeFast_sound ch2A_node_chk_60 (by omega) (by omega) else (if h : i < 27717 then checkRangeFast_sound ch2A_node_chk_61 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_62 (by omega) (by omega))) else (if h : i < 28624 then checkRangeFast_sound ch2A_node_chk_63 (by omega) (by omega) else (if h : i < 29121 then checkRangeFast_sound ch2A_node_chk_64 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_65 (by omega) (by omega))))
          else
            if h : i < 35297 then
              if h : i < 31843 then
                (if h : i < 30580 then (if h : i < 30164 then checkRangeFast_sound ch2A_node_chk_66 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_67 (by omega) (by omega)) else (if h : i < 31013 then checkRangeFast_sound ch2A_node_chk_68 (by omega) (by omega) else (if h : i < 31431 then checkRangeFast_sound ch2A_node_chk_69 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_70 (by omega) (by omega))))
              else
                (if h : i < 33231 then (if h : i < 32281 then checkRangeFast_sound ch2A_node_chk_71 (by omega) (by omega) else (if h : i < 32699 then checkRangeFast_sound ch2A_node_chk_72 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_73 (by omega) (by omega))) else (if h : i < 34305 then checkRangeFast_sound ch2A_node_chk_74 (by omega) (by omega) else (if h : i < 34886 then checkRangeFast_sound ch2A_node_chk_75 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_76 (by omega) (by omega))))
            else
              if h : i < 37824 then
                (if h : i < 36561 then (if h : i < 35719 then checkRangeFast_sound ch2A_node_chk_77 (by omega) (by omega) else (if h : i < 36121 then checkRangeFast_sound ch2A_node_chk_78 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_79 (by omega) (by omega))) else (if h : i < 36984 then checkRangeFast_sound ch2A_node_chk_80 (by omega) (by omega) else (if h : i < 37386 then checkRangeFast_sound ch2A_node_chk_81 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_82 (by omega) (by omega))))
              else
                (if h : i < 39108 then (if h : i < 38264 then checkRangeFast_sound ch2A_node_chk_83 (by omega) (by omega) else (if h : i < 38675 then checkRangeFast_sound ch2A_node_chk_84 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_85 (by omega) (by omega))) else (if h : i < 39501 then checkRangeFast_sound ch2A_node_chk_86 (by omega) (by omega) else (if h : i < 39945 then checkRangeFast_sound ch2A_node_chk_87 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_88 (by omega) (by omega))))
      else
        if h : i < 76091 then
          if h : i < 57658 then
            if h : i < 52957 then
              if h : i < 43821 then
                (if h : i < 41561 then (if h : i < 40977 then checkRangeFast_sound ch2A_node_chk_89 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_90 (by omega) (by omega)) else (if h : i < 42175 then checkRangeFast_sound ch2A_node_chk_91 (by omega) (by omega) else (if h : i < 42836 then checkRangeFast_sound ch2A_node_chk_92 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_93 (by omega) (by omega))))
              else
                (if h : i < 51329 then (if h : i < 45357 then checkRangeFast_sound ch2A_node_chk_94 (by omega) (by omega) else (if h : i < 48331 then checkRangeFast_sound ch2A_node_chk_95 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_96 (by omega) (by omega))) else (if h : i < 52120 then checkRangeFast_sound ch2A_node_chk_97 (by omega) (by omega) else (if h : i < 52535 then checkRangeFast_sound ch2A_node_chk_98 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_99 (by omega) (by omega))))
            else
              if h : i < 55060 then
                (if h : i < 53792 then (if h : i < 53347 then checkRangeFast_sound ch2A_node_chk_100 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_101 (by omega) (by omega)) else (if h : i < 54222 then checkRangeFast_sound ch2A_node_chk_102 (by omega) (by omega) else (if h : i < 54625 then checkRangeFast_sound ch2A_node_chk_103 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_104 (by omega) (by omega))))
              else
                (if h : i < 56340 then (if h : i < 55495 then checkRangeFast_sound ch2A_node_chk_105 (by omega) (by omega) else (if h : i < 55903 then checkRangeFast_sound ch2A_node_chk_106 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_107 (by omega) (by omega))) else (if h : i < 56729 then checkRangeFast_sound ch2A_node_chk_108 (by omega) (by omega) else (if h : i < 57175 then checkRangeFast_sound ch2A_node_chk_109 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_110 (by omega) (by omega))))
          else
            if h : i < 70212 then
              if h : i < 61006 then
                (if h : i < 58771 then (if h : i < 58187 then checkRangeFast_sound ch2A_node_chk_111 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_112 (by omega) (by omega)) else (if h : i < 59399 then checkRangeFast_sound ch2A_node_chk_113 (by omega) (by omega) else (if h : i < 60069 then checkRangeFast_sound ch2A_node_chk_114 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_115 (by omega) (by omega))))
              else
                (if h : i < 68403 then (if h : i < 62527 then checkRangeFast_sound ch2A_node_chk_116 (by omega) (by omega) else (if h : i < 65405 then checkRangeFast_sound ch2A_node_chk_117 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_118 (by omega) (by omega))) else (if h : i < 69353 then checkRangeFast_sound ch2A_node_chk_119 (by omega) (by omega) else (if h : i < 69776 then checkRangeFast_sound ch2A_node_chk_120 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_121 (by omega) (by omega))))
            else
              if h : i < 72915 then
                (if h : i < 71558 then (if h : i < 70623 then checkRangeFast_sound ch2A_node_chk_122 (by omega) (by omega) else (if h : i < 71093 then checkRangeFast_sound ch2A_node_chk_123 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_124 (by omega) (by omega))) else (if h : i < 71987 then checkRangeFast_sound ch2A_node_chk_125 (by omega) (by omega) else (if h : i < 72451 then checkRangeFast_sound ch2A_node_chk_126 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_127 (by omega) (by omega))))
              else
                (if h : i < 74273 then (if h : i < 73338 then checkRangeFast_sound ch2A_node_chk_128 (by omega) (by omega) else (if h : i < 73808 then checkRangeFast_sound ch2A_node_chk_129 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_130 (by omega) (by omega))) else (if h : i < 74756 then checkRangeFast_sound ch2A_node_chk_131 (by omega) (by omega) else (if h : i < 75294 then checkRangeFast_sound ch2A_node_chk_132 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_133 (by omega) (by omega))))
        else
          if h : i < 98853 then
            if h : i < 90234 then
              if h : i < 81591 then
                (if h : i < 77703 then (if h : i < 76905 then checkRangeFast_sound ch2A_node_chk_134 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_135 (by omega) (by omega)) else (if h : i < 78484 then checkRangeFast_sound ch2A_node_chk_136 (by omega) (by omega) else (if h : i < 79388 then checkRangeFast_sound ch2A_node_chk_137 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_138 (by omega) (by omega))))
              else
                (if h : i < 87813 then (if h : i < 84589 then checkRangeFast_sound ch2A_node_chk_139 (by omega) (by omega) else (if h : i < 86830 then checkRangeFast_sound ch2A_node_chk_140 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_141 (by omega) (by omega))) else (if h : i < 88648 then checkRangeFast_sound ch2A_node_chk_142 (by omega) (by omega) else (if h : i < 89439 then checkRangeFast_sound ch2A_node_chk_143 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_144 (by omega) (by omega))))
            else
              if h : i < 94223 then
                (if h : i < 91833 then (if h : i < 91027 then checkRangeFast_sound ch2A_node_chk_145 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_146 (by omega) (by omega)) else (if h : i < 92608 then checkRangeFast_sound ch2A_node_chk_147 (by omega) (by omega) else (if h : i < 93431 then checkRangeFast_sound ch2A_node_chk_148 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_149 (by omega) (by omega))))
              else
                (if h : i < 96615 then (if h : i < 95016 then checkRangeFast_sound ch2A_node_chk_150 (by omega) (by omega) else (if h : i < 95812 then checkRangeFast_sound ch2A_node_chk_151 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_152 (by omega) (by omega))) else (if h : i < 97389 then checkRangeFast_sound ch2A_node_chk_153 (by omega) (by omega) else (if h : i < 98212 then checkRangeFast_sound ch2A_node_chk_154 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_155 (by omega) (by omega))))
          else
            if h : i < 105118 then
              if h : i < 100975 then
                (if h : i < 99697 then (if h : i < 99270 then checkRangeFast_sound ch2A_node_chk_156 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_157 (by omega) (by omega)) else (if h : i < 100113 then checkRangeFast_sound ch2A_node_chk_158 (by omega) (by omega) else (if h : i < 100533 then checkRangeFast_sound ch2A_node_chk_159 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_160 (by omega) (by omega))))
              else
                (if h : i < 103334 then (if h : i < 101422 then checkRangeFast_sound ch2A_node_chk_161 (by omega) (by omega) else (if h : i < 101957 then checkRangeFast_sound ch2A_node_chk_162 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_163 (by omega) (by omega))) else (if h : i < 104040 then checkRangeFast_sound ch2A_node_chk_164 (by omega) (by omega) else (if h : i < 104585 then checkRangeFast_sound ch2A_node_chk_165 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_166 (by omega) (by omega))))
            else
              if h : i < 108494 then
                (if h : i < 106820 then (if h : i < 105691 then checkRangeFast_sound ch2A_node_chk_167 (by omega) (by omega) else (if h : i < 106248 then checkRangeFast_sound ch2A_node_chk_168 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_169 (by omega) (by omega))) else (if h : i < 107394 then checkRangeFast_sound ch2A_node_chk_170 (by omega) (by omega) else (if h : i < 107964 then checkRangeFast_sound ch2A_node_chk_171 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_172 (by omega) (by omega))))
              else
                (if h : i < 112679 then (if h : i < 109109 then checkRangeFast_sound ch2A_node_chk_173 (by omega) (by omega) else (if h : i < 109754 then checkRangeFast_sound ch2A_node_chk_174 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_175 (by omega) (by omega))) else (if h : i < 115676 then checkRangeFast_sound ch2A_node_chk_176 (by omega) (by omega) else (if h : i < 118673 then checkRangeFast_sound ch2A_node_chk_177 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_178 (by omega) (by omega))))
    else
      if h : i < 209636 then
        if h : i < 158366 then
          if h : i < 141078 then
            if h : i < 129054 then
              if h : i < 124884 then
                (if h : i < 122790 then (if h : i < 122064 then checkRangeFast_sound ch2A_node_chk_179 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_180 (by omega) (by omega)) else (if h : i < 123493 then checkRangeFast_sound ch2A_node_chk_181 (by omega) (by omega) else (if h : i < 124190 then checkRangeFast_sound ch2A_node_chk_182 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_183 (by omega) (by omega))))
              else
                (if h : i < 126972 then (if h : i < 125579 then checkRangeFast_sound ch2A_node_chk_184 (by omega) (by omega) else (if h : i < 126277 then checkRangeFast_sound ch2A_node_chk_185 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_186 (by omega) (by omega))) else (if h : i < 127664 then checkRangeFast_sound ch2A_node_chk_187 (by omega) (by omega) else (if h : i < 128357 then checkRangeFast_sound ch2A_node_chk_188 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_189 (by omega) (by omega))))
            else
              if h : i < 133458 then
                (if h : i < 130451 then (if h : i < 129747 then checkRangeFast_sound ch2A_node_chk_190 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_191 (by omega) (by omega)) else (if h : i < 131245 then checkRangeFast_sound ch2A_node_chk_192 (by omega) (by omega) else (if h : i < 132263 then checkRangeFast_sound ch2A_node_chk_193 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_194 (by omega) (by omega))))
              else
                (if h : i < 138865 then (if h : i < 134678 then checkRangeFast_sound ch2A_node_chk_195 (by omega) (by omega) else (if h : i < 137296 then checkRangeFast_sound ch2A_node_chk_196 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_197 (by omega) (by omega))) else (if h : i < 139648 then checkRangeFast_sound ch2A_node_chk_198 (by omega) (by omega) else (if h : i < 140377 then checkRangeFast_sound ch2A_node_chk_199 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_200 (by omega) (by omega))))
          else
            if h : i < 148949 then
              if h : i < 144555 then
                (if h : i < 142471 then (if h : i < 141774 then checkRangeFast_sound ch2A_node_chk_201 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_202 (by omega) (by omega)) else (if h : i < 143168 then checkRangeFast_sound ch2A_node_chk_203 (by omega) (by omega) else (if h : i < 143860 then checkRangeFast_sound ch2A_node_chk_204 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_205 (by omega) (by omega))))
              else
                (if h : i < 146640 then (if h : i < 145252 then checkRangeFast_sound ch2A_node_chk_206 (by omega) (by omega) else (if h : i < 145946 then checkRangeFast_sound ch2A_node_chk_207 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_208 (by omega) (by omega))) else (if h : i < 147337 then checkRangeFast_sound ch2A_node_chk_209 (by omega) (by omega) else (if h : i < 148079 then checkRangeFast_sound ch2A_node_chk_210 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_211 (by omega) (by omega))))
            else
              if h : i < 155807 then
                (if h : i < 151204 then (if h : i < 150077 then checkRangeFast_sound ch2A_node_chk_212 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_213 (by omega) (by omega)) else (if h : i < 152917 then checkRangeFast_sound ch2A_node_chk_214 (by omega) (by omega) else (if h : i < 155398 then checkRangeFast_sound ch2A_node_chk_215 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_216 (by omega) (by omega))))
              else
                (if h : i < 157077 then (if h : i < 156223 then checkRangeFast_sound ch2A_node_chk_217 (by omega) (by omega) else (if h : i < 156641 then checkRangeFast_sound ch2A_node_chk_218 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_219 (by omega) (by omega))) else (if h : i < 157477 then checkRangeFast_sound ch2A_node_chk_220 (by omega) (by omega) else (if h : i < 157906 then checkRangeFast_sound ch2A_node_chk_221 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_222 (by omega) (by omega))))
        else
          if h : i < 182854 then
            if h : i < 174420 then
              if h : i < 162263 then
                (if h : i < 159377 then (if h : i < 158827 then checkRangeFast_sound ch2A_node_chk_223 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_224 (by omega) (by omega)) else (if h : i < 159999 then checkRangeFast_sound ch2A_node_chk_225 (by omega) (by omega) else (if h : i < 160815 then checkRangeFast_sound ch2A_node_chk_226 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_227 (by omega) (by omega))))
              else
                (if h : i < 169789 then (if h : i < 164174 then checkRangeFast_sound ch2A_node_chk_228 (by omega) (by omega) else (if h : i < 166792 then checkRangeFast_sound ch2A_node_chk_229 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_230 (by omega) (by omega))) else (if h : i < 172649 then checkRangeFast_sound ch2A_node_chk_231 (by omega) (by omega) else (if h : i < 173653 then checkRangeFast_sound ch2A_node_chk_232 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_233 (by omega) (by omega))))
            else
              if h : i < 178034 then
                (if h : i < 175824 then (if h : i < 175128 then checkRangeFast_sound ch2A_node_chk_234 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_235 (by omega) (by omega)) else (if h : i < 176529 then checkRangeFast_sound ch2A_node_chk_236 (by omega) (by omega) else (if h : i < 177267 then checkRangeFast_sound ch2A_node_chk_237 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_238 (by omega) (by omega))))
              else
                (if h : i < 180407 then (if h : i < 178813 then checkRangeFast_sound ch2A_node_chk_239 (by omega) (by omega) else (if h : i < 179587 then checkRangeFast_sound ch2A_node_chk_240 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_241 (by omega) (by omega))) else (if h : i < 181202 then checkRangeFast_sound ch2A_node_chk_242 (by omega) (by omega) else (if h : i < 181995 then checkRangeFast_sound ch2A_node_chk_243 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_244 (by omega) (by omega))))
          else
            if h : i < 192671 then
              if h : i < 190084 then
                (if h : i < 185137 then (if h : i < 183917 then checkRangeFast_sound ch2A_node_chk_245 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_246 (by omega) (by omega)) else (if h : i < 186299 then checkRangeFast_sound ch2A_node_chk_247 (by omega) (by omega) else (if h : i < 188773 then checkRangeFast_sound ch2A_node_chk_248 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_249 (by omega) (by omega))))
              else
                (if h : i < 191343 then (if h : i < 190517 then checkRangeFast_sound ch2A_node_chk_250 (by omega) (by omega) else (if h : i < 190937 then checkRangeFast_sound ch2A_node_chk_251 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_252 (by omega) (by omega))) else (if h : i < 191788 then checkRangeFast_sound ch2A_node_chk_253 (by omega) (by omega) else (if h : i < 192241 then checkRangeFast_sound ch2A_node_chk_254 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_255 (by omega) (by omega))))
            else
              if h : i < 201791 then
                (if h : i < 194447 then (if h : i < 193189 then checkRangeFast_sound ch2A_node_chk_256 (by omega) (by omega) else (if h : i < 193768 then checkRangeFast_sound ch2A_node_chk_257 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_258 (by omega) (by omega))) else (if h : i < 195797 then checkRangeFast_sound ch2A_node_chk_259 (by omega) (by omega) else (if h : i < 198794 then checkRangeFast_sound ch2A_node_chk_260 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_261 (by omega) (by omega))))
              else
                (if h : i < 207609 then (if h : i < 204788 then checkRangeFast_sound ch2A_node_chk_262 (by omega) (by omega) else (if h : i < 207183 then checkRangeFast_sound ch2A_node_chk_263 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_264 (by omega) (by omega))) else (if h : i < 208142 then checkRangeFast_sound ch2A_node_chk_265 (by omega) (by omega) else (if h : i < 208858 then checkRangeFast_sound ch2A_node_chk_266 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_267 (by omega) (by omega))))
      else
        if h : i < 295338 then
          if h : i < 254164 then
            if h : i < 227662 then
              if h : i < 221391 then
                (if h : i < 212432 then (if h : i < 210658 then checkRangeFast_sound ch2A_node_chk_268 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_269 (by omega) (by omega)) else (if h : i < 215397 then checkRangeFast_sound ch2A_node_chk_270 (by omega) (by omega) else (if h : i < 218394 then checkRangeFast_sound ch2A_node_chk_271 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_272 (by omega) (by omega))))
              else
                (if h : i < 225260 then (if h : i < 224359 then checkRangeFast_sound ch2A_node_chk_273 (by omega) (by omega) else (if h : i < 224775 then checkRangeFast_sound ch2A_node_chk_274 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_275 (by omega) (by omega))) else (if h : i < 225917 then checkRangeFast_sound ch2A_node_chk_276 (by omega) (by omega) else (if h : i < 226708 then checkRangeFast_sound ch2A_node_chk_277 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_278 (by omega) (by omega))))
            else
              if h : i < 240996 then
                (if h : i < 232005 then (if h : i < 229184 then checkRangeFast_sound ch2A_node_chk_279 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_280 (by omega) (by omega)) else (if h : i < 235002 then checkRangeFast_sound ch2A_node_chk_281 (by omega) (by omega) else (if h : i < 237999 then checkRangeFast_sound ch2A_node_chk_282 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_283 (by omega) (by omega))))
              else
                (if h : i < 245173 then (if h : i < 241946 then checkRangeFast_sound ch2A_node_chk_284 (by omega) (by omega) else (if h : i < 242464 then checkRangeFast_sound ch2A_node_chk_285 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_286 (by omega) (by omega))) else (if h : i < 248170 then checkRangeFast_sound ch2A_node_chk_287 (by omega) (by omega) else (if h : i < 251167 then checkRangeFast_sound ch2A_node_chk_288 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_289 (by omega) (by omega))))
          else
            if h : i < 277965 then
              if h : i < 264331 then
                (if h : i < 259042 then (if h : i < 257161 then checkRangeFast_sound ch2A_node_chk_290 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_291 (by omega) (by omega)) else (if h : i < 259524 then checkRangeFast_sound ch2A_node_chk_292 (by omega) (by omega) else (if h : i < 261334 then checkRangeFast_sound ch2A_node_chk_293 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_294 (by omega) (by omega))))
              else
                (if h : i < 273322 then (if h : i < 267328 then checkRangeFast_sound ch2A_node_chk_295 (by omega) (by omega) else (if h : i < 270325 then checkRangeFast_sound ch2A_node_chk_296 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_297 (by omega) (by omega))) else (if h : i < 276191 then checkRangeFast_sound ch2A_node_chk_298 (by omega) (by omega) else (if h : i < 277198 then checkRangeFast_sound ch2A_node_chk_299 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_300 (by omega) (by omega))))
            else
              if h : i < 283385 then
                (if h : i < 280073 then (if h : i < 278671 then checkRangeFast_sound ch2A_node_chk_301 (by omega) (by omega) else (if h : i < 279365 then checkRangeFast_sound ch2A_node_chk_302 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_303 (by omega) (by omega))) else (if h : i < 280853 then checkRangeFast_sound ch2A_node_chk_304 (by omega) (by omega) else (if h : i < 281820 then checkRangeFast_sound ch2A_node_chk_305 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_306 (by omega) (by omega))))
              else
                (if h : i < 291114 then (if h : i < 285379 then checkRangeFast_sound ch2A_node_chk_307 (by omega) (by omega) else (if h : i < 288117 then checkRangeFast_sound ch2A_node_chk_308 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_309 (by omega) (by omega))) else (if h : i < 293646 then checkRangeFast_sound ch2A_node_chk_310 (by omega) (by omega) else (if h : i < 294598 then checkRangeFast_sound ch2A_node_chk_311 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_312 (by omega) (by omega))))
        else
          if h : i < 328550 then
            if h : i < 311991 then
              if h : i < 299346 then
                (if h : i < 296742 then (if h : i < 296035 then checkRangeFast_sound ch2A_node_chk_313 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_314 (by omega) (by omega)) else (if h : i < 297465 then checkRangeFast_sound ch2A_node_chk_315 (by omega) (by omega) else (if h : i < 298261 then checkRangeFast_sound ch2A_node_chk_316 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_317 (by omega) (by omega))))
              else
                (if h : i < 305903 then (if h : i < 300952 then checkRangeFast_sound ch2A_node_chk_318 (by omega) (by omega) else (if h : i < 303066 then checkRangeFast_sound ch2A_node_chk_319 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_320 (by omega) (by omega))) else (if h : i < 308900 then checkRangeFast_sound ch2A_node_chk_321 (by omega) (by omega) else (if h : i < 311129 then checkRangeFast_sound ch2A_node_chk_322 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_323 (by omega) (by omega))))
            else
              if h : i < 315684 then
                (if h : i < 313422 then (if h : i < 312723 then checkRangeFast_sound ch2A_node_chk_324 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_325 (by omega) (by omega)) else (if h : i < 314126 then checkRangeFast_sound ch2A_node_chk_326 (by omega) (by omega) else (if h : i < 314840 then checkRangeFast_sound ch2A_node_chk_327 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_328 (by omega) (by omega))))
              else
                (if h : i < 320779 then (if h : i < 316822 then checkRangeFast_sound ch2A_node_chk_329 (by omega) (by omega) else (if h : i < 318546 then checkRangeFast_sound ch2A_node_chk_330 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_331 (by omega) (by omega))) else (if h : i < 323688 then checkRangeFast_sound ch2A_node_chk_332 (by omega) (by omega) else (if h : i < 326685 then checkRangeFast_sound ch2A_node_chk_333 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_334 (by omega) (by omega))))
          else
            if h : i < 346384 then
              if h : i < 332483 then
                (if h : i < 330132 then (if h : i < 329395 then checkRangeFast_sound ch2A_node_chk_335 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_336 (by omega) (by omega)) else (if h : i < 330895 then checkRangeFast_sound ch2A_node_chk_337 (by omega) (by omega) else (if h : i < 331658 then checkRangeFast_sound ch2A_node_chk_338 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_339 (by omega) (by omega))))
              else
                (if h : i < 339880 then (if h : i < 333918 then checkRangeFast_sound ch2A_node_chk_340 (by omega) (by omega) else (if h : i < 336883 then checkRangeFast_sound ch2A_node_chk_341 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_342 (by omega) (by omega))) else (if h : i < 342877 then checkRangeFast_sound ch2A_node_chk_343 (by omega) (by omega) else (if h : i < 345414 then checkRangeFast_sound ch2A_node_chk_344 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_345 (by omega) (by omega))))
            else
              if h : i < 353077 then
                (if h : i < 348631 then (if h : i < 347138 then checkRangeFast_sound ch2A_node_chk_346 (by omega) (by omega) else (if h : i < 347885 then checkRangeFast_sound ch2A_node_chk_347 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_348 (by omega) (by omega))) else (if h : i < 349388 then checkRangeFast_sound ch2A_node_chk_349 (by omega) (by omega) else (if h : i < 350492 then checkRangeFast_sound ch2A_node_chk_350 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_351 (by omega) (by omega))))
              else
                (if h : i < 362068 then (if h : i < 356074 then checkRangeFast_sound ch2A_node_chk_352 (by omega) (by omega) else (if h : i < 359071 then checkRangeFast_sound ch2A_node_chk_353 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_354 (by omega) (by omega))) else (if h : i < 363346 then checkRangeFast_sound ch2A_node_chk_355 (by omega) (by omega) else (if h : i < 364149 then checkRangeFast_sound ch2A_node_chk_356 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_357 (by omega) (by omega))))
  else
    if h : i < 663562 then
      if h : i < 505852 then
        if h : i < 437697 then
          if h : i < 400646 then
            if h : i < 382599 then
              if h : i < 372259 then
                (if h : i < 366375 then (if h : i < 365635 then checkRangeFast_sound ch2A_node_chk_358 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_359 (by omega) (by omega)) else (if h : i < 367285 then checkRangeFast_sound ch2A_node_chk_360 (by omega) (by omega) else (if h : i < 369263 then checkRangeFast_sound ch2A_node_chk_361 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_362 (by omega) (by omega))))
              else
                (if h : i < 380243 then (if h : i < 375255 then checkRangeFast_sound ch2A_node_chk_363 (by omega) (by omega) else (if h : i < 378251 then checkRangeFast_sound ch2A_node_chk_364 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_365 (by omega) (by omega))) else (if h : i < 381125 then checkRangeFast_sound ch2A_node_chk_366 (by omega) (by omega) else (if h : i < 381859 then checkRangeFast_sound ch2A_node_chk_367 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_368 (by omega) (by omega))))
            else
              if h : i < 391445 then
                (if h : i < 384174 then (if h : i < 383366 then checkRangeFast_sound ch2A_node_chk_369 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_370 (by omega) (by omega)) else (if h : i < 385549 then checkRangeFast_sound ch2A_node_chk_371 (by omega) (by omega) else (if h : i < 388449 then checkRangeFast_sound ch2A_node_chk_372 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_373 (by omega) (by omega))))
              else
                (if h : i < 398205 then (if h : i < 394441 then checkRangeFast_sound ch2A_node_chk_374 (by omega) (by omega) else (if h : i < 397125 then checkRangeFast_sound ch2A_node_chk_375 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_376 (by omega) (by omega))) else (if h : i < 399048 then checkRangeFast_sound ch2A_node_chk_377 (by omega) (by omega) else (if h : i < 399822 then checkRangeFast_sound ch2A_node_chk_378 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_379 (by omega) (by omega))))
          else
            if h : i < 418794 then
              if h : i < 411843 then
                (if h : i < 402919 then (if h : i < 401486 then checkRangeFast_sound ch2A_node_chk_380 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_381 (by omega) (by omega)) else (if h : i < 405851 then checkRangeFast_sound ch2A_node_chk_382 (by omega) (by omega) else (if h : i < 408847 then checkRangeFast_sound ch2A_node_chk_383 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_384 (by omega) (by omega))))
              else
                (if h : i < 416339 then (if h : i < 414428 then checkRangeFast_sound ch2A_node_chk_385 (by omega) (by omega) else (if h : i < 415506 then checkRangeFast_sound ch2A_node_chk_386 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_387 (by omega) (by omega))) else (if h : i < 417121 then checkRangeFast_sound ch2A_node_chk_388 (by omega) (by omega) else (if h : i < 417949 then checkRangeFast_sound ch2A_node_chk_389 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_390 (by omega) (by omega))))
            else
              if h : i < 431768 then
                (if h : i < 423265 then (if h : i < 420277 then checkRangeFast_sound ch2A_node_chk_391 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_392 (by omega) (by omega)) else (if h : i < 426261 then checkRangeFast_sound ch2A_node_chk_393 (by omega) (by omega) else (if h : i < 429257 then checkRangeFast_sound ch2A_node_chk_394 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_395 (by omega) (by omega))))
              else
                (if h : i < 434444 then (if h : i < 432814 then checkRangeFast_sound ch2A_node_chk_396 (by omega) (by omega) else (if h : i < 433632 then checkRangeFast_sound ch2A_node_chk_397 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_398 (by omega) (by omega))) else (if h : i < 435249 then checkRangeFast_sound ch2A_node_chk_399 (by omega) (by omega) else (if h : i < 436104 then checkRangeFast_sound ch2A_node_chk_400 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_401 (by omega) (by omega))))
        else
          if h : i < 473928 then
            if h : i < 458108 then
              if h : i < 450131 then
                (if h : i < 443689 then (if h : i < 440693 then checkRangeFast_sound ch2A_node_chk_402 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_403 (by omega) (by omega)) else (if h : i < 446685 then checkRangeFast_sound ch2A_node_chk_404 (by omega) (by omega) else (if h : i < 449102 then checkRangeFast_sound ch2A_node_chk_405 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_406 (by omega) (by omega))))
              else
                (if h : i < 452544 then (if h : i < 450929 then checkRangeFast_sound ch2A_node_chk_407 (by omega) (by omega) else (if h : i < 451752 then checkRangeFast_sound ch2A_node_chk_408 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_409 (by omega) (by omega))) else (if h : i < 453399 then checkRangeFast_sound ch2A_node_chk_410 (by omega) (by omega) else (if h : i < 455112 then checkRangeFast_sound ch2A_node_chk_411 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_412 (by omega) (by omega))))
            else
              if h : i < 467109 then
                (if h : i < 464100 then (if h : i < 461104 then checkRangeFast_sound ch2A_node_chk_413 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_414 (by omega) (by omega)) else (if h : i < 466116 then checkRangeFast_sound ch2A_node_chk_415 (by omega) (by omega) else (if h : i < 466528 then checkRangeFast_sound ch2A_node_chk_416 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_417 (by omega) (by omega))))
              else
                (if h : i < 469359 then (if h : i < 467877 then checkRangeFast_sound ch2A_node_chk_418 (by omega) (by omega) else (if h : i < 468611 then checkRangeFast_sound ch2A_node_chk_419 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_420 (by omega) (by omega))) else (if h : i < 470132 then checkRangeFast_sound ch2A_node_chk_421 (by omega) (by omega) else (if h : i < 471216 then checkRangeFast_sound ch2A_node_chk_422 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_423 (by omega) (by omega))))
          else
            if h : i < 486770 then
              if h : i < 484000 then
                (if h : i < 479920 then (if h : i < 476924 then checkRangeFast_sound ch2A_node_chk_424 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_425 (by omega) (by omega)) else (if h : i < 482916 then checkRangeFast_sound ch2A_node_chk_426 (by omega) (by omega) else (if h : i < 483585 then checkRangeFast_sound ch2A_node_chk_427 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_428 (by omega) (by omega))))
              else
                (if h : i < 485291 then (if h : i < 484427 then checkRangeFast_sound ch2A_node_chk_429 (by omega) (by omega) else (if h : i < 484842 then checkRangeFast_sound ch2A_node_chk_430 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_431 (by omega) (by omega))) else (if h : i < 485756 then checkRangeFast_sound ch2A_node_chk_432 (by omega) (by omega) else (if h : i < 486244 then checkRangeFast_sound ch2A_node_chk_433 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_434 (by omega) (by omega))))
            else
              if h : i < 499920 then
                (if h : i < 490932 then (if h : i < 487434 then checkRangeFast_sound ch2A_node_chk_435 (by omega) (by omega) else (if h : i < 488373 then checkRangeFast_sound ch2A_node_chk_436 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_437 (by omega) (by omega))) else (if h : i < 493928 then checkRangeFast_sound ch2A_node_chk_438 (by omega) (by omega) else (if h : i < 496924 then checkRangeFast_sound ch2A_node_chk_439 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_440 (by omega) (by omega))))
              else
                (if h : i < 503104 then (if h : i < 501426 then checkRangeFast_sound ch2A_node_chk_441 (by omega) (by omega) else (if h : i < 502308 then checkRangeFast_sound ch2A_node_chk_442 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_443 (by omega) (by omega))) else (if h : i < 503910 then checkRangeFast_sound ch2A_node_chk_444 (by omega) (by omega) else (if h : i < 504696 then checkRangeFast_sound ch2A_node_chk_445 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_446 (by omega) (by omega))))
      else
        if h : i < 587781 then
          if h : i < 547225 then
            if h : i < 526401 then
              if h : i < 518831 then
                (if h : i < 511666 then (if h : i < 508670 then checkRangeFast_sound ch2A_node_chk_447 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_448 (by omega) (by omega)) else (if h : i < 514662 then checkRangeFast_sound ch2A_node_chk_449 (by omega) (by omega) else (if h : i < 517658 then checkRangeFast_sound ch2A_node_chk_450 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_451 (by omega) (by omega))))
              else
                (if h : i < 521281 then (if h : i < 519685 then checkRangeFast_sound ch2A_node_chk_452 (by omega) (by omega) else (if h : i < 520495 then checkRangeFast_sound ch2A_node_chk_453 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_454 (by omega) (by omega))) else (if h : i < 522116 then checkRangeFast_sound ch2A_node_chk_455 (by omega) (by omega) else (if h : i < 523405 then checkRangeFast_sound ch2A_node_chk_456 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_457 (by omega) (by omega))))
            else
              if h : i < 537105 then
                (if h : i < 532393 then (if h : i < 529397 then checkRangeFast_sound ch2A_node_chk_458 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_459 (by omega) (by omega)) else (if h : i < 535157 then checkRangeFast_sound ch2A_node_chk_460 (by omega) (by omega) else (if h : i < 536266 then checkRangeFast_sound ch2A_node_chk_461 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_462 (by omega) (by omega))))
              else
                (if h : i < 539561 then (if h : i < 537883 then checkRangeFast_sound ch2A_node_chk_463 (by omega) (by omega) else (if h : i < 538707 then checkRangeFast_sound ch2A_node_chk_464 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_465 (by omega) (by omega))) else (if h : i < 541233 then checkRangeFast_sound ch2A_node_chk_466 (by omega) (by omega) else (if h : i < 544229 then checkRangeFast_sound ch2A_node_chk_467 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_468 (by omega) (by omega))))
          else
            if h : i < 565549 then
              if h : i < 554651 then
                (if h : i < 552381 then (if h : i < 550221 then checkRangeFast_sound ch2A_node_chk_469 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_470 (by omega) (by omega)) else (if h : i < 552963 then checkRangeFast_sound ch2A_node_chk_471 (by omega) (by omega) else (if h : i < 553805 then checkRangeFast_sound ch2A_node_chk_472 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_473 (by omega) (by omega))))
              else
                (if h : i < 557170 then (if h : i < 555448 then checkRangeFast_sound ch2A_node_chk_474 (by omega) (by omega) else (if h : i < 556234 then checkRangeFast_sound ch2A_node_chk_475 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_476 (by omega) (by omega))) else (if h : i < 559557 then checkRangeFast_sound ch2A_node_chk_477 (by omega) (by omega) else (if h : i < 562553 then checkRangeFast_sound ch2A_node_chk_478 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_479 (by omega) (by omega))))
            else
              if h : i < 573652 then
                (if h : i < 571250 then (if h : i < 568545 then checkRangeFast_sound ch2A_node_chk_480 (by omega) (by omega) else (if h : i < 570351 then checkRangeFast_sound ch2A_node_chk_481 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_482 (by omega) (by omega))) else (if h : i < 572064 then checkRangeFast_sound ch2A_node_chk_483 (by omega) (by omega) else (if h : i < 572845 then checkRangeFast_sound ch2A_node_chk_484 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_485 (by omega) (by omega))))
              else
                (if h : i < 580397 then (if h : i < 574729 then checkRangeFast_sound ch2A_node_chk_486 (by omega) (by omega) else (if h : i < 577401 then checkRangeFast_sound ch2A_node_chk_487 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_488 (by omega) (by omega))) else (if h : i < 583393 then checkRangeFast_sound ch2A_node_chk_489 (by omega) (by omega) else (if h : i < 586389 then checkRangeFast_sound ch2A_node_chk_490 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_491 (by omega) (by omega))))
        else
          if h : i < 624290 then
            if h : i < 606077 then
              if h : i < 592280 then
                (if h : i < 589461 then (if h : i < 588660 then checkRangeFast_sound ch2A_node_chk_492 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_493 (by omega) (by omega)) else (if h : i < 590268 then checkRangeFast_sound ch2A_node_chk_494 (by omega) (by omega) else (if h : i < 591046 then checkRangeFast_sound ch2A_node_chk_495 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_496 (by omega) (by omega))))
              else
                (if h : i < 601220 then (if h : i < 595228 then checkRangeFast_sound ch2A_node_chk_497 (by omega) (by omega) else (if h : i < 598224 then checkRangeFast_sound ch2A_node_chk_498 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_499 (by omega) (by omega))) else (if h : i < 604095 then checkRangeFast_sound ch2A_node_chk_500 (by omega) (by omega) else (if h : i < 605225 then checkRangeFast_sound ch2A_node_chk_501 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_502 (by omega) (by omega))))
            else
              if h : i < 613057 then
                (if h : i < 607659 then (if h : i < 606872 then checkRangeFast_sound ch2A_node_chk_503 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_504 (by omega) (by omega)) else (if h : i < 608512 then checkRangeFast_sound ch2A_node_chk_505 (by omega) (by omega) else (if h : i < 610062 then checkRangeFast_sound ch2A_node_chk_506 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_507 (by omega) (by omega))))
              else
                (if h : i < 621602 then (if h : i < 616052 then checkRangeFast_sound ch2A_node_chk_508 (by omega) (by omega) else (if h : i < 619047 then checkRangeFast_sound ch2A_node_chk_509 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_510 (by omega) (by omega))) else (if h : i < 622659 then checkRangeFast_sound ch2A_node_chk_511 (by omega) (by omega) else (if h : i < 623472 then checkRangeFast_sound ch2A_node_chk_512 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_513 (by omega) (by omega))))
          else
            if h : i < 642493 then
              if h : i < 633891 then
                (if h : i < 625955 then (if h : i < 625089 then checkRangeFast_sound ch2A_node_chk_514 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_515 (by omega) (by omega)) else (if h : i < 627901 then checkRangeFast_sound ch2A_node_chk_516 (by omega) (by omega) else (if h : i < 630896 then checkRangeFast_sound ch2A_node_chk_517 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_518 (by omega) (by omega))))
              else
                (if h : i < 640072 then (if h : i < 636886 then checkRangeFast_sound ch2A_node_chk_519 (by omega) (by omega) else (if h : i < 639094 then checkRangeFast_sound ch2A_node_chk_520 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_521 (by omega) (by omega))) else (if h : i < 640908 then checkRangeFast_sound ch2A_node_chk_522 (by omega) (by omega) else (if h : i < 641701 then checkRangeFast_sound ch2A_node_chk_523 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_524 (by omega) (by omega))))
            else
              if h : i < 656586 then
                (if h : i < 648724 then (if h : i < 643416 then checkRangeFast_sound ch2A_node_chk_525 (by omega) (by omega) else (if h : i < 645729 then checkRangeFast_sound ch2A_node_chk_526 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_527 (by omega) (by omega))) else (if h : i < 651719 then checkRangeFast_sound ch2A_node_chk_528 (by omega) (by omega) else (if h : i < 654714 then checkRangeFast_sound ch2A_node_chk_529 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_530 (by omega) (by omega))))
              else
                (if h : i < 659107 then (if h : i < 657505 then checkRangeFast_sound ch2A_node_chk_531 (by omega) (by omega) else (if h : i < 658319 then checkRangeFast_sound ch2A_node_chk_532 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_533 (by omega) (by omega))) else (if h : i < 659910 then checkRangeFast_sound ch2A_node_chk_534 (by omega) (by omega) else (if h : i < 660937 then checkRangeFast_sound ch2A_node_chk_535 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_536 (by omega) (by omega))))
    else
      if h : i < 823969 then
        if h : i < 744571 then
          if h : i < 705213 then
            if h : i < 684384 then
              if h : i < 674923 then
                (if h : i < 669552 then (if h : i < 666557 then checkRangeFast_sound ch2A_node_chk_537 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_538 (by omega) (by omega)) else (if h : i < 672547 then checkRangeFast_sound ch2A_node_chk_539 (by omega) (by omega) else (if h : i < 674027 then checkRangeFast_sound ch2A_node_chk_540 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_541 (by omega) (by omega))))
              else
                (if h : i < 677296 then (if h : i < 675718 then checkRangeFast_sound ch2A_node_chk_542 (by omega) (by omega) else (if h : i < 676522 then checkRangeFast_sound ch2A_node_chk_543 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_544 (by omega) (by omega))) else (if h : i < 678509 then checkRangeFast_sound ch2A_node_chk_545 (by omega) (by omega) else (if h : i < 681389 then checkRangeFast_sound ch2A_node_chk_546 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_547 (by omega) (by omega))))
            else
              if h : i < 693138 then
                (if h : i < 690332 then (if h : i < 687379 then checkRangeFast_sound ch2A_node_chk_548 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_549 (by omega) (by omega)) else (if h : i < 691480 then checkRangeFast_sound ch2A_node_chk_550 (by omega) (by omega) else (if h : i < 692330 then checkRangeFast_sound ch2A_node_chk_551 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_552 (by omega) (by omega))))
              else
                (if h : i < 696228 then (if h : i < 693912 then checkRangeFast_sound ch2A_node_chk_553 (by omega) (by omega) else (if h : i < 694762 then checkRangeFast_sound ch2A_node_chk_554 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_555 (by omega) (by omega))) else (if h : i < 699223 then checkRangeFast_sound ch2A_node_chk_556 (by omega) (by omega) else (if h : i < 702218 then checkRangeFast_sound ch2A_node_chk_557 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_558 (by omega) (by omega))))
          else
            if h : i < 725353 then
              if h : i < 711351 then
                (if h : i < 708908 then (if h : i < 707820 then checkRangeFast_sound ch2A_node_chk_559 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_560 (by omega) (by omega)) else (if h : i < 709739 then checkRangeFast_sound ch2A_node_chk_561 (by omega) (by omega) else (if h : i < 710535 then checkRangeFast_sound ch2A_node_chk_562 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_563 (by omega) (by omega))))
              else
                (if h : i < 717055 then (if h : i < 712198 then checkRangeFast_sound ch2A_node_chk_564 (by omega) (by omega) else (if h : i < 714060 then checkRangeFast_sound ch2A_node_chk_565 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_566 (by omega) (by omega))) else (if h : i < 720050 then checkRangeFast_sound ch2A_node_chk_567 (by omega) (by omega) else (if h : i < 723045 then checkRangeFast_sound ch2A_node_chk_568 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_569 (by omega) (by omega))))
            else
              if h : i < 731901 then
                (if h : i < 727963 then (if h : i < 726331 then checkRangeFast_sound ch2A_node_chk_570 (by omega) (by omega) else (if h : i < 727162 then checkRangeFast_sound ch2A_node_chk_571 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_572 (by omega) (by omega))) else (if h : i < 728756 then checkRangeFast_sound ch2A_node_chk_573 (by omega) (by omega) else (if h : i < 729652 then checkRangeFast_sound ch2A_node_chk_574 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_575 (by omega) (by omega))))
              else
                (if h : i < 740886 then (if h : i < 734896 then checkRangeFast_sound ch2A_node_chk_576 (by omega) (by omega) else (if h : i < 737891 then checkRangeFast_sound ch2A_node_chk_577 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_578 (by omega) (by omega))) else (if h : i < 742830 then checkRangeFast_sound ch2A_node_chk_579 (by omega) (by omega) else (if h : i < 743760 then checkRangeFast_sound ch2A_node_chk_580 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_581 (by omega) (by omega))))
        else
          if h : i < 781004 then
            if h : i < 762773 then
              if h : i < 752701 then
                (if h : i < 746162 then (if h : i < 745364 then checkRangeFast_sound ch2A_node_chk_582 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_583 (by omega) (by omega)) else (if h : i < 747169 then checkRangeFast_sound ch2A_node_chk_584 (by omega) (by omega) else (if h : i < 749707 then checkRangeFast_sound ch2A_node_chk_585 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_586 (by omega) (by omega))))
              else
                (if h : i < 760285 then (if h : i < 755695 then checkRangeFast_sound ch2A_node_chk_587 (by omega) (by omega) else (if h : i < 758689 then checkRangeFast_sound ch2A_node_chk_588 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_589 (by omega) (by omega))) else (if h : i < 761168 then checkRangeFast_sound ch2A_node_chk_590 (by omega) (by omega) else (if h : i < 761968 then checkRangeFast_sound ch2A_node_chk_591 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_592 (by omega) (by omega))))
            else
              if h : i < 773519 then
                (if h : i < 764715 then (if h : i < 763561 then checkRangeFast_sound ch2A_node_chk_593 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_594 (by omega) (by omega)) else (if h : i < 767531 then checkRangeFast_sound ch2A_node_chk_595 (by omega) (by omega) else (if h : i < 770525 then checkRangeFast_sound ch2A_node_chk_596 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_597 (by omega) (by omega))))
              else
                (if h : i < 778569 then (if h : i < 776513 then checkRangeFast_sound ch2A_node_chk_598 (by omega) (by omega) else (if h : i < 777724 then checkRangeFast_sound ch2A_node_chk_599 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_600 (by omega) (by omega))) else (if h : i < 779381 then checkRangeFast_sound ch2A_node_chk_601 (by omega) (by omega) else (if h : i < 780159 then checkRangeFast_sound ch2A_node_chk_602 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_603 (by omega) (by omega))))
          else
            if h : i < 800172 then
              if h : i < 794057 then
                (if h : i < 785350 then (if h : i < 782356 then checkRangeFast_sound ch2A_node_chk_604 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_605 (by omega) (by omega)) else (if h : i < 788344 then checkRangeFast_sound ch2A_node_chk_606 (by omega) (by omega) else (if h : i < 791338 then checkRangeFast_sound ch2A_node_chk_607 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_608 (by omega) (by omega))))
              else
                (if h : i < 796770 then (if h : i < 795150 then checkRangeFast_sound ch2A_node_chk_609 (by omega) (by omega) else (if h : i < 795993 then checkRangeFast_sound ch2A_node_chk_610 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_611 (by omega) (by omega))) else (if h : i < 797592 then checkRangeFast_sound ch2A_node_chk_612 (by omega) (by omega) else (if h : i < 798444 then checkRangeFast_sound ch2A_node_chk_613 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_614 (by omega) (by omega))))
            else
              if h : i < 813378 then
                (if h : i < 809154 then (if h : i < 803166 then checkRangeFast_sound ch2A_node_chk_615 (by omega) (by omega) else (if h : i < 806160 then checkRangeFast_sound ch2A_node_chk_616 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_617 (by omega) (by omega))) else (if h : i < 811568 then checkRangeFast_sound ch2A_node_chk_618 (by omega) (by omega) else (if h : i < 812582 then checkRangeFast_sound ch2A_node_chk_619 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_620 (by omega) (by omega))))
              else
                (if h : i < 815880 then (if h : i < 814203 then checkRangeFast_sound ch2A_node_chk_621 (by omega) (by omega) else (if h : i < 814996 then checkRangeFast_sound ch2A_node_chk_622 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_623 (by omega) (by omega))) else (if h : i < 817981 then checkRangeFast_sound ch2A_node_chk_624 (by omega) (by omega) else (if h : i < 820975 then checkRangeFast_sound ch2A_node_chk_625 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_626 (by omega) (by omega))))
      else
        if h : i < 901651 then
          if h : i < 863931 then
            if h : i < 844755 then
              if h : i < 831608 then
                (if h : i < 829040 then (if h : i < 826963 then checkRangeFast_sound ch2A_node_chk_627 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_628 (by omega) (by omega)) else (if h : i < 829970 then checkRangeFast_sound ch2A_node_chk_629 (by omega) (by omega) else (if h : i < 830814 then checkRangeFast_sound ch2A_node_chk_630 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_631 (by omega) (by omega))))
              else
                (if h : i < 835773 then (if h : i < 832385 then checkRangeFast_sound ch2A_node_chk_632 (by omega) (by omega) else (if h : i < 833351 then checkRangeFast_sound ch2A_node_chk_633 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_634 (by omega) (by omega))) else (if h : i < 838767 then checkRangeFast_sound ch2A_node_chk_635 (by omega) (by omega) else (if h : i < 841761 then checkRangeFast_sound ch2A_node_chk_636 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_637 (by omega) (by omega))))
            else
              if h : i < 849803 then
                (if h : i < 847402 then (if h : i < 846520 then checkRangeFast_sound ch2A_node_chk_638 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_639 (by omega) (by omega)) else (if h : i < 848207 then checkRangeFast_sound ch2A_node_chk_640 (by omega) (by omega) else (if h : i < 849002 then checkRangeFast_sound ch2A_node_chk_641 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_642 (by omega) (by omega))))
              else
                (if h : i < 856594 then (if h : i < 850892 then checkRangeFast_sound ch2A_node_chk_643 (by omega) (by omega) else (if h : i < 853601 then checkRangeFast_sound ch2A_node_chk_644 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_645 (by omega) (by omega))) else (if h : i < 859587 then checkRangeFast_sound ch2A_node_chk_646 (by omega) (by omega) else (if h : i < 862580 then checkRangeFast_sound ch2A_node_chk_647 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_648 (by omega) (by omega))))
          else
            if h : i < 882498 then
              if h : i < 869436 then
                (if h : i < 865656 then (if h : i < 864817 then checkRangeFast_sound ch2A_node_chk_649 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_650 (by omega) (by omega)) else (if h : i < 866491 then checkRangeFast_sound ch2A_node_chk_651 (by omega) (by omega) else (if h : i < 867475 then checkRangeFast_sound ch2A_node_chk_652 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_653 (by omega) (by omega))))
              else
                (if h : i < 878415 then (if h : i < 872429 then checkRangeFast_sound ch2A_node_chk_654 (by omega) (by omega) else (if h : i < 875422 then checkRangeFast_sound ch2A_node_chk_655 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_656 (by omega) (by omega))) else (if h : i < 880683 then checkRangeFast_sound ch2A_node_chk_657 (by omega) (by omega) else (if h : i < 881668 then checkRangeFast_sound ch2A_node_chk_658 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_659 (by omega) (by omega))))
            else
              if h : i < 893232 then
                (if h : i < 884987 then (if h : i < 883291 then checkRangeFast_sound ch2A_node_chk_660 (by omega) (by omega) else (if h : i < 884087 then checkRangeFast_sound ch2A_node_chk_661 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_662 (by omega) (by omega))) else (if h : i < 887246 then checkRangeFast_sound ch2A_node_chk_663 (by omega) (by omega) else (if h : i < 890239 then checkRangeFast_sound ch2A_node_chk_664 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_665 (by omega) (by omega))))
              else
                (if h : i < 899099 then (if h : i < 896225 then checkRangeFast_sound ch2A_node_chk_666 (by omega) (by omega) else (if h : i < 898161 then checkRangeFast_sound ch2A_node_chk_667 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_668 (by omega) (by omega))) else (if h : i < 899937 then checkRangeFast_sound ch2A_node_chk_669 (by omega) (by omega) else (if h : i < 900775 then checkRangeFast_sound ch2A_node_chk_670 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_671 (by omega) (by omega))))
        else
          if h : i < 949415 then
            if h : i < 930422 then
              if h : i < 914726 then
                (if h : i < 906071 then (if h : i < 903079 then checkRangeFast_sound ch2A_node_chk_672 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_673 (by omega) (by omega)) else (if h : i < 909063 then checkRangeFast_sound ch2A_node_chk_674 (by omega) (by omega) else (if h : i < 912055 then checkRangeFast_sound ch2A_node_chk_675 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_676 (by omega) (by omega))))
              else
                (if h : i < 921446 then (if h : i < 915537 then checkRangeFast_sound ch2A_node_chk_677 (by omega) (by omega) else (if h : i < 918454 then checkRangeFast_sound ch2A_node_chk_678 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_679 (by omega) (by omega))) else (if h : i < 924438 then checkRangeFast_sound ch2A_node_chk_680 (by omega) (by omega) else (if h : i < 927430 then checkRangeFast_sound ch2A_node_chk_681 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_682 (by omega) (by omega))))
            else
              if h : i < 934898 then
                (if h : i < 932690 then (if h : i < 932162 then checkRangeFast_sound ch2A_node_chk_683 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_684 (by omega) (by omega)) else (if h : i < 933302 then checkRangeFast_sound ch2A_node_chk_685 (by omega) (by omega) else (if h : i < 934030 then checkRangeFast_sound ch2A_node_chk_686 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_687 (by omega) (by omega))))
              else
                (if h : i < 941644 then (if h : i < 936228 then checkRangeFast_sound ch2A_node_chk_688 (by omega) (by omega) else (if h : i < 938652 then checkRangeFast_sound ch2A_node_chk_689 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_690 (by omega) (by omega))) else (if h : i < 944636 then checkRangeFast_sound ch2A_node_chk_691 (by omega) (by omega) else (if h : i < 947628 then checkRangeFast_sound ch2A_node_chk_692 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_693 (by omega) (by omega))))
          else
            if h : i < 968912 then
              if h : i < 953452 then
                (if h : i < 950548 then (if h : i < 949940 then checkRangeFast_sound ch2A_node_chk_694 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_695 (by omega) (by omega)) else (if h : i < 951276 then checkRangeFast_sound ch2A_node_chk_696 (by omega) (by omega) else (if h : i < 952125 then checkRangeFast_sound ch2A_node_chk_697 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_698 (by omega) (by omega))))
              else
                (if h : i < 961851 then (if h : i < 955869 then checkRangeFast_sound ch2A_node_chk_699 (by omega) (by omega) else (if h : i < 958860 then checkRangeFast_sound ch2A_node_chk_700 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_701 (by omega) (by omega))) else (if h : i < 964842 then checkRangeFast_sound ch2A_node_chk_702 (by omega) (by omega) else (if h : i < 967182 then checkRangeFast_sound ch2A_node_chk_703 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_704 (by omega) (by omega))))
            else
              if h : i < 984888 then
                (if h : i < 976927 then (if h : i < 971023 then checkRangeFast_sound ch2A_node_chk_705 (by omega) (by omega) else (if h : i < 973936 then checkRangeFast_sound ch2A_node_chk_706 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_707 (by omega) (by omega))) else (if h : i < 979918 then checkRangeFast_sound ch2A_node_chk_708 (by omega) (by omega) else (if h : i < 982909 then checkRangeFast_sound ch2A_node_chk_709 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_710 (by omega) (by omega))))
              else
                (if h : i < 991997 then (if h : i < 986683 then checkRangeFast_sound ch2A_node_chk_711 (by omega) (by omega) else (if h : i < 989016 then checkRangeFast_sound ch2A_node_chk_712 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_713 (by omega) (by omega))) else (if h : i < 994986 then checkRangeFast_sound ch2A_node_chk_714 (by omega) (by omega) else (if h : i < 997975 then checkRangeFast_sound ch2A_node_chk_715 (by omega) (by omega) else checkRangeFast_sound ch2A_node_chk_716 (by omega) (by omega))))

private theorem ch2A_vext_all : ∀ i < 243226, (checkVExtAt ch2A_Ns 48 ch2A_vecs ch2A_extTbl ch2A_outPoolsI ch2A_vExt) i = true := fun i hi =>
  if h : i < 101408 then
    if h : i < 45720 then
      if h : i < 18492 then
        if h : i < 7783 then
          if h : i < 3686 then
            if h : i < 1601 then
              (if h : i < 667 then (if h : i < 390 then checkRangeFast_sound ch2A_vext_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_1 (by omega) (by omega)) else (if h : i < 989 then checkRangeFast_sound ch2A_vext_chk_2 (by omega) (by omega) else (if h : i < 1291 then checkRangeFast_sound ch2A_vext_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_4 (by omega) (by omega))))
            else
              (if h : i < 2572 then (if h : i < 1912 then checkRangeFast_sound ch2A_vext_chk_5 (by omega) (by omega) else (if h : i < 2233 then checkRangeFast_sound ch2A_vext_chk_6 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_7 (by omega) (by omega))) else (if h : i < 2887 then checkRangeFast_sound ch2A_vext_chk_8 (by omega) (by omega) else (if h : i < 3274 then checkRangeFast_sound ch2A_vext_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_10 (by omega) (by omega))))
          else
            if h : i < 5597 then
              (if h : i < 4419 then (if h : i < 4067 then checkRangeFast_sound ch2A_vext_chk_11 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_12 (by omega) (by omega)) else (if h : i < 4832 then checkRangeFast_sound ch2A_vext_chk_13 (by omega) (by omega) else (if h : i < 5178 then checkRangeFast_sound ch2A_vext_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_15 (by omega) (by omega))))
            else
              (if h : i < 6636 then (if h : i < 5988 then checkRangeFast_sound ch2A_vext_chk_16 (by omega) (by omega) else (if h : i < 6361 then checkRangeFast_sound ch2A_vext_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_18 (by omega) (by omega))) else (if h : i < 6973 then checkRangeFast_sound ch2A_vext_chk_19 (by omega) (by omega) else (if h : i < 7398 then checkRangeFast_sound ch2A_vext_chk_20 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_21 (by omega) (by omega))))
        else
          if h : i < 12401 then
            if h : i < 9741 then
              (if h : i < 8556 then (if h : i < 8187 then checkRangeFast_sound ch2A_vext_chk_22 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_23 (by omega) (by omega)) else (if h : i < 8939 then checkRangeFast_sound ch2A_vext_chk_24 (by omega) (by omega) else (if h : i < 9354 then checkRangeFast_sound ch2A_vext_chk_25 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_26 (by omega) (by omega))))
            else
              (if h : i < 11059 then (if h : i < 10198 then checkRangeFast_sound ch2A_vext_chk_27 (by omega) (by omega) else (if h : i < 10611 then checkRangeFast_sound ch2A_vext_chk_28 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_29 (by omega) (by omega))) else (if h : i < 11520 then checkRangeFast_sound ch2A_vext_chk_30 (by omega) (by omega) else (if h : i < 11950 then checkRangeFast_sound ch2A_vext_chk_31 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_32 (by omega) (by omega))))
          else
            if h : i < 15049 then
              (if h : i < 13733 then (if h : i < 12833 then checkRangeFast_sound ch2A_vext_chk_33 (by omega) (by omega) else (if h : i < 13263 then checkRangeFast_sound ch2A_vext_chk_34 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_35 (by omega) (by omega))) else (if h : i < 14176 then checkRangeFast_sound ch2A_vext_chk_36 (by omega) (by omega) else (if h : i < 14564 then checkRangeFast_sound ch2A_vext_chk_37 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_38 (by omega) (by omega))))
            else
              (if h : i < 16363 then (if h : i < 15426 then checkRangeFast_sound ch2A_vext_chk_39 (by omega) (by omega) else (if h : i < 15857 then checkRangeFast_sound ch2A_vext_chk_40 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_41 (by omega) (by omega))) else (if h : i < 17113 then checkRangeFast_sound ch2A_vext_chk_42 (by omega) (by omega) else (if h : i < 17904 then checkRangeFast_sound ch2A_vext_chk_43 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_44 (by omega) (by omega))))
      else
        if h : i < 30167 then
          if h : i < 23811 then
            if h : i < 20648 then
              (if h : i < 19282 then (if h : i < 18870 then checkRangeFast_sound ch2A_vext_chk_45 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_46 (by omega) (by omega)) else (if h : i < 19715 then checkRangeFast_sound ch2A_vext_chk_47 (by omega) (by omega) else (if h : i < 20118 then checkRangeFast_sound ch2A_vext_chk_48 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_49 (by omega) (by omega))))
            else
              (if h : i < 22572 then (if h : i < 21346 then checkRangeFast_sound ch2A_vext_chk_50 (by omega) (by omega) else (if h : i < 22072 then checkRangeFast_sound ch2A_vext_chk_51 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_52 (by omega) (by omega))) else (if h : i < 23001 then checkRangeFast_sound ch2A_vext_chk_53 (by omega) (by omega) else (if h : i < 23394 then checkRangeFast_sound ch2A_vext_chk_54 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_55 (by omega) (by omega))))
          else
            if h : i < 26191 then
              (if h : i < 25001 then (if h : i < 24218 then checkRangeFast_sound ch2A_vext_chk_56 (by omega) (by omega) else (if h : i < 24605 then checkRangeFast_sound ch2A_vext_chk_57 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_58 (by omega) (by omega))) else (if h : i < 25423 then checkRangeFast_sound ch2A_vext_chk_59 (by omega) (by omega) else (if h : i < 25784 then checkRangeFast_sound ch2A_vext_chk_60 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_61 (by omega) (by omega))))
            else
              (if h : i < 27871 then (if h : i < 26584 then checkRangeFast_sound ch2A_vext_chk_62 (by omega) (by omega) else (if h : i < 27100 then checkRangeFast_sound ch2A_vext_chk_63 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_64 (by omega) (by omega))) else (if h : i < 28608 then checkRangeFast_sound ch2A_vext_chk_65 (by omega) (by omega) else (if h : i < 29373 then checkRangeFast_sound ch2A_vext_chk_66 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_67 (by omega) (by omega))))
        else
          if h : i < 38949 then
            if h : i < 34324 then
              (if h : i < 31825 then (if h : i < 30960 then checkRangeFast_sound ch2A_vext_chk_68 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_69 (by omega) (by omega)) else (if h : i < 32743 then checkRangeFast_sound ch2A_vext_chk_70 (by omega) (by omega) else (if h : i < 33500 then checkRangeFast_sound ch2A_vext_chk_71 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_72 (by omega) (by omega))))
            else
              (if h : i < 36593 then (if h : i < 34991 then checkRangeFast_sound ch2A_vext_chk_73 (by omega) (by omega) else (if h : i < 35819 then checkRangeFast_sound ch2A_vext_chk_74 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_75 (by omega) (by omega))) else (if h : i < 37274 then checkRangeFast_sound ch2A_vext_chk_76 (by omega) (by omega) else (if h : i < 38149 then checkRangeFast_sound ch2A_vext_chk_77 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_78 (by omega) (by omega))))
          else
            if h : i < 42624 then
              (if h : i < 41060 then (if h : i < 39798 then checkRangeFast_sound ch2A_vext_chk_79 (by omega) (by omega) else (if h : i < 40553 then checkRangeFast_sound ch2A_vext_chk_80 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_81 (by omega) (by omega))) else (if h : i < 41565 then checkRangeFast_sound ch2A_vext_chk_82 (by omega) (by omega) else (if h : i < 42159 then checkRangeFast_sound ch2A_vext_chk_83 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_84 (by omega) (by omega))))
            else
              (if h : i < 44009 then (if h : i < 43079 then checkRangeFast_sound ch2A_vext_chk_85 (by omega) (by omega) else (if h : i < 43530 then checkRangeFast_sound ch2A_vext_chk_86 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_87 (by omega) (by omega))) else (if h : i < 44592 then checkRangeFast_sound ch2A_vext_chk_88 (by omega) (by omega) else (if h : i < 45272 then checkRangeFast_sound ch2A_vext_chk_89 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_90 (by omega) (by omega))))
    else
      if h : i < 74447 then
        if h : i < 58188 then
          if h : i < 51918 then
            if h : i < 48301 then
              (if h : i < 46758 then (if h : i < 46257 then checkRangeFast_sound ch2A_vext_chk_91 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_92 (by omega) (by omega)) else (if h : i < 47262 then checkRangeFast_sound ch2A_vext_chk_93 (by omega) (by omega) else (if h : i < 47778 then checkRangeFast_sound ch2A_vext_chk_94 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_95 (by omega) (by omega))))
            else
              (if h : i < 49903 then (if h : i < 48808 then checkRangeFast_sound ch2A_vext_chk_96 (by omega) (by omega) else (if h : i < 49325 then checkRangeFast_sound ch2A_vext_chk_97 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_98 (by omega) (by omega))) else (if h : i < 50751 then checkRangeFast_sound ch2A_vext_chk_99 (by omega) (by omega) else (if h : i < 51425 then checkRangeFast_sound ch2A_vext_chk_100 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_101 (by omega) (by omega))))
          else
            if h : i < 54996 then
              (if h : i < 53143 then (if h : i < 52423 then checkRangeFast_sound ch2A_vext_chk_102 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_103 (by omega) (by omega)) else (if h : i < 53930 then checkRangeFast_sound ch2A_vext_chk_104 (by omega) (by omega) else (if h : i < 54433 then checkRangeFast_sound ch2A_vext_chk_105 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_106 (by omega) (by omega))))
            else
              (if h : i < 56497 then (if h : i < 55495 then checkRangeFast_sound ch2A_vext_chk_107 (by omega) (by omega) else (if h : i < 55988 then checkRangeFast_sound ch2A_vext_chk_108 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_109 (by omega) (by omega))) else (if h : i < 57003 then checkRangeFast_sound ch2A_vext_chk_110 (by omega) (by omega) else (if h : i < 57489 then checkRangeFast_sound ch2A_vext_chk_111 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_112 (by omega) (by omega))))
        else
          if h : i < 67524 then
            if h : i < 62400 then
              (if h : i < 59871 then (if h : i < 58998 then checkRangeFast_sound ch2A_vext_chk_113 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_114 (by omega) (by omega)) else (if h : i < 60674 then checkRangeFast_sound ch2A_vext_chk_115 (by omega) (by omega) else (if h : i < 61491 then checkRangeFast_sound ch2A_vext_chk_116 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_117 (by omega) (by omega))))
            else
              (if h : i < 64924 then (if h : i < 63261 then checkRangeFast_sound ch2A_vext_chk_118 (by omega) (by omega) else (if h : i < 64082 then checkRangeFast_sound ch2A_vext_chk_119 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_120 (by omega) (by omega))) else (if h : i < 65781 then checkRangeFast_sound ch2A_vext_chk_121 (by omega) (by omega) else (if h : i < 66634 then checkRangeFast_sound ch2A_vext_chk_122 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_123 (by omega) (by omega))))
          else
            if h : i < 70524 then
              (if h : i < 69292 then (if h : i < 68317 then checkRangeFast_sound ch2A_vext_chk_124 (by omega) (by omega) else (if h : i < 68923 then checkRangeFast_sound ch2A_vext_chk_125 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_126 (by omega) (by omega))) else (if h : i < 69692 then checkRangeFast_sound ch2A_vext_chk_127 (by omega) (by omega) else (if h : i < 70039 then checkRangeFast_sound ch2A_vext_chk_128 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_129 (by omega) (by omega))))
            else
              (if h : i < 72566 then (if h : i < 70971 then checkRangeFast_sound ch2A_vext_chk_130 (by omega) (by omega) else (if h : i < 71732 then checkRangeFast_sound ch2A_vext_chk_131 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_132 (by omega) (by omega))) else (if h : i < 73427 then checkRangeFast_sound ch2A_vext_chk_133 (by omega) (by omega) else (if h : i < 73909 then checkRangeFast_sound ch2A_vext_chk_134 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_135 (by omega) (by omega))))
      else
        if h : i < 87580 then
          if h : i < 79851 then
            if h : i < 77449 then
              (if h : i < 75601 then (if h : i < 74958 then checkRangeFast_sound ch2A_vext_chk_136 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_137 (by omega) (by omega)) else (if h : i < 76430 then checkRangeFast_sound ch2A_vext_chk_138 (by omega) (by omega) else (if h : i < 77122 then checkRangeFast_sound ch2A_vext_chk_139 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_140 (by omega) (by omega))))
            else
              (if h : i < 78515 then (if h : i < 77785 then checkRangeFast_sound ch2A_vext_chk_141 (by omega) (by omega) else (if h : i < 78141 then checkRangeFast_sound ch2A_vext_chk_142 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_143 (by omega) (by omega))) else (if h : i < 78927 then checkRangeFast_sound ch2A_vext_chk_144 (by omega) (by omega) else (if h : i < 79390 then checkRangeFast_sound ch2A_vext_chk_145 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_146 (by omega) (by omega))))
          else
            if h : i < 84033 then
              (if h : i < 81959 then (if h : i < 80355 then checkRangeFast_sound ch2A_vext_chk_147 (by omega) (by omega) else (if h : i < 81159 then checkRangeFast_sound ch2A_vext_chk_148 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_149 (by omega) (by omega))) else (if h : i < 82817 then checkRangeFast_sound ch2A_vext_chk_150 (by omega) (by omega) else (if h : i < 83446 then checkRangeFast_sound ch2A_vext_chk_151 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_152 (by omega) (by omega))))
            else
              (if h : i < 85828 then (if h : i < 84484 then checkRangeFast_sound ch2A_vext_chk_153 (by omega) (by omega) else (if h : i < 85012 then checkRangeFast_sound ch2A_vext_chk_154 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_155 (by omega) (by omega))) else (if h : i < 86503 then checkRangeFast_sound ch2A_vext_chk_156 (by omega) (by omega) else (if h : i < 86993 then checkRangeFast_sound ch2A_vext_chk_157 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_158 (by omega) (by omega))))
        else
          if h : i < 94448 then
            if h : i < 90412 then
              (if h : i < 88909 then (if h : i < 88342 then checkRangeFast_sound ch2A_vext_chk_159 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_160 (by omega) (by omega)) else (if h : i < 89381 then checkRangeFast_sound ch2A_vext_chk_161 (by omega) (by omega) else (if h : i < 89874 then checkRangeFast_sound ch2A_vext_chk_162 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_163 (by omega) (by omega))))
            else
              (if h : i < 92734 then (if h : i < 91162 then checkRangeFast_sound ch2A_vext_chk_164 (by omega) (by omega) else (if h : i < 92093 then checkRangeFast_sound ch2A_vext_chk_165 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_166 (by omega) (by omega))) else (if h : i < 93300 then checkRangeFast_sound ch2A_vext_chk_167 (by omega) (by omega) else (if h : i < 93907 then checkRangeFast_sound ch2A_vext_chk_168 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_169 (by omega) (by omega))))
          else
            if h : i < 97772 then
              (if h : i < 96171 then (if h : i < 95023 then checkRangeFast_sound ch2A_vext_chk_170 (by omega) (by omega) else (if h : i < 95568 then checkRangeFast_sound ch2A_vext_chk_171 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_172 (by omega) (by omega))) else (if h : i < 96683 then checkRangeFast_sound ch2A_vext_chk_173 (by omega) (by omega) else (if h : i < 97258 then checkRangeFast_sound ch2A_vext_chk_174 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_175 (by omega) (by omega))))
            else
              (if h : i < 99463 then (if h : i < 98344 then checkRangeFast_sound ch2A_vext_chk_176 (by omega) (by omega) else (if h : i < 98878 then checkRangeFast_sound ch2A_vext_chk_177 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_178 (by omega) (by omega))) else (if h : i < 100297 then checkRangeFast_sound ch2A_vext_chk_179 (by omega) (by omega) else (if h : i < 100844 then checkRangeFast_sound ch2A_vext_chk_180 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_181 (by omega) (by omega))))
  else
    if h : i < 170523 then
      if h : i < 134879 then
        if h : i < 117735 then
          if h : i < 108135 then
            if h : i < 104694 then
              (if h : i < 102963 then (if h : i < 102091 then checkRangeFast_sound ch2A_vext_chk_182 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_183 (by omega) (by omega)) else (if h : i < 103490 then checkRangeFast_sound ch2A_vext_chk_184 (by omega) (by omega) else (if h : i < 104074 then checkRangeFast_sound ch2A_vext_chk_185 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_186 (by omega) (by omega))))
            else
              (if h : i < 106366 then (if h : i < 105180 then checkRangeFast_sound ch2A_vext_chk_187 (by omega) (by omega) else (if h : i < 105775 then checkRangeFast_sound ch2A_vext_chk_188 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_189 (by omega) (by omega))) else (if h : i < 106897 then checkRangeFast_sound ch2A_vext_chk_190 (by omega) (by omega) else (if h : i < 107506 then checkRangeFast_sound ch2A_vext_chk_191 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_192 (by omega) (by omega))))
          else
            if h : i < 112507 then
              (if h : i < 109869 then (if h : i < 109035 then checkRangeFast_sound ch2A_vext_chk_193 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_194 (by omega) (by omega)) else (if h : i < 110737 then checkRangeFast_sound ch2A_vext_chk_195 (by omega) (by omega) else (if h : i < 111625 then checkRangeFast_sound ch2A_vext_chk_196 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_197 (by omega) (by omega))))
            else
              (if h : i < 115250 then (if h : i < 113425 then checkRangeFast_sound ch2A_vext_chk_198 (by omega) (by omega) else (if h : i < 114405 then checkRangeFast_sound ch2A_vext_chk_199 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_200 (by omega) (by omega))) else (if h : i < 116104 then checkRangeFast_sound ch2A_vext_chk_201 (by omega) (by omega) else (if h : i < 116932 then checkRangeFast_sound ch2A_vext_chk_202 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_203 (by omega) (by omega))))
        else
          if h : i < 125468 then
            if h : i < 121027 then
              (if h : i < 119187 then (if h : i < 118490 then checkRangeFast_sound ch2A_vext_chk_204 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_205 (by omega) (by omega)) else (if h : i < 119843 then checkRangeFast_sound ch2A_vext_chk_206 (by omega) (by omega) else (if h : i < 120331 then checkRangeFast_sound ch2A_vext_chk_207 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_208 (by omega) (by omega))))
            else
              (if h : i < 122924 then (if h : i < 121707 then checkRangeFast_sound ch2A_vext_chk_209 (by omega) (by omega) else (if h : i < 122269 then checkRangeFast_sound ch2A_vext_chk_210 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_211 (by omega) (by omega))) else (if h : i < 123742 then checkRangeFast_sound ch2A_vext_chk_212 (by omega) (by omega) else (if h : i < 124592 then checkRangeFast_sound ch2A_vext_chk_213 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_214 (by omega) (by omega))))
          else
            if h : i < 130646 then
              (if h : i < 128133 then (if h : i < 126394 then checkRangeFast_sound ch2A_vext_chk_215 (by omega) (by omega) else (if h : i < 127255 then checkRangeFast_sound ch2A_vext_chk_216 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_217 (by omega) (by omega))) else (if h : i < 128963 then checkRangeFast_sound ch2A_vext_chk_218 (by omega) (by omega) else (if h : i < 129748 then checkRangeFast_sound ch2A_vext_chk_219 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_220 (by omega) (by omega))))
            else
              (if h : i < 132790 then (if h : i < 131372 then checkRangeFast_sound ch2A_vext_chk_221 (by omega) (by omega) else (if h : i < 131959 then checkRangeFast_sound ch2A_vext_chk_222 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_223 (by omega) (by omega))) else (if h : i < 133571 then checkRangeFast_sound ch2A_vext_chk_224 (by omega) (by omega) else (if h : i < 134190 then checkRangeFast_sound ch2A_vext_chk_225 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_226 (by omega) (by omega))))
      else
        if h : i < 153122 then
          if h : i < 142945 then
            if h : i < 138166 then
              (if h : i < 136373 then (if h : i < 135745 then checkRangeFast_sound ch2A_vext_chk_227 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_228 (by omega) (by omega)) else (if h : i < 136919 then checkRangeFast_sound ch2A_vext_chk_229 (by omega) (by omega) else (if h : i < 137568 then checkRangeFast_sound ch2A_vext_chk_230 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_231 (by omega) (by omega))))
            else
              (if h : i < 140438 then (if h : i < 138793 then checkRangeFast_sound ch2A_vext_chk_232 (by omega) (by omega) else (if h : i < 139566 then checkRangeFast_sound ch2A_vext_chk_233 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_234 (by omega) (by omega))) else (if h : i < 141265 then checkRangeFast_sound ch2A_vext_chk_235 (by omega) (by omega) else (if h : i < 142140 then checkRangeFast_sound ch2A_vext_chk_236 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_237 (by omega) (by omega))))
          else
            if h : i < 148187 then
              (if h : i < 145626 then (if h : i < 143836 then checkRangeFast_sound ch2A_vext_chk_238 (by omega) (by omega) else (if h : i < 144742 then checkRangeFast_sound ch2A_vext_chk_239 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_240 (by omega) (by omega))) else (if h : i < 146478 then checkRangeFast_sound ch2A_vext_chk_241 (by omega) (by omega) else (if h : i < 147355 then checkRangeFast_sound ch2A_vext_chk_242 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_243 (by omega) (by omega))))
            else
              (if h : i < 150639 then (if h : i < 149007 then checkRangeFast_sound ch2A_vext_chk_244 (by omega) (by omega) else (if h : i < 149816 then checkRangeFast_sound ch2A_vext_chk_245 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_246 (by omega) (by omega))) else (if h : i < 151405 then checkRangeFast_sound ch2A_vext_chk_247 (by omega) (by omega) else (if h : i < 152267 then checkRangeFast_sound ch2A_vext_chk_248 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_249 (by omega) (by omega))))
        else
          if h : i < 161208 then
            if h : i < 156584 then
              (if h : i < 154408 then (if h : i < 153642 then checkRangeFast_sound ch2A_vext_chk_250 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_251 (by omega) (by omega)) else (if h : i < 155169 then checkRangeFast_sound ch2A_vext_chk_252 (by omega) (by omega) else (if h : i < 155830 then checkRangeFast_sound ch2A_vext_chk_253 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_254 (by omega) (by omega))))
            else
              (if h : i < 158587 then (if h : i < 157155 then checkRangeFast_sound ch2A_vext_chk_255 (by omega) (by omega) else (if h : i < 157777 then checkRangeFast_sound ch2A_vext_chk_256 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_257 (by omega) (by omega))) else (if h : i < 159451 then checkRangeFast_sound ch2A_vext_chk_258 (by omega) (by omega) else (if h : i < 160304 then checkRangeFast_sound ch2A_vext_chk_259 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_260 (by omega) (by omega))))
          else
            if h : i < 166012 then
              (if h : i < 163845 then (if h : i < 162126 then checkRangeFast_sound ch2A_vext_chk_261 (by omega) (by omega) else (if h : i < 162998 then checkRangeFast_sound ch2A_vext_chk_262 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_263 (by omega) (by omega))) else (if h : i < 164718 then checkRangeFast_sound ch2A_vext_chk_264 (by omega) (by omega) else (if h : i < 165567 then checkRangeFast_sound ch2A_vext_chk_265 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_266 (by omega) (by omega))))
            else
              (if h : i < 168356 then (if h : i < 166529 then checkRangeFast_sound ch2A_vext_chk_267 (by omega) (by omega) else (if h : i < 167371 then checkRangeFast_sound ch2A_vext_chk_268 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_269 (by omega) (by omega))) else (if h : i < 169191 then checkRangeFast_sound ch2A_vext_chk_270 (by omega) (by omega) else (if h : i < 169732 then checkRangeFast_sound ch2A_vext_chk_271 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_272 (by omega) (by omega))))
    else
      if h : i < 203449 then
        if h : i < 186116 then
          if h : i < 178416 then
            if h : i < 174339 then
              (if h : i < 171931 then (if h : i < 171332 then checkRangeFast_sound ch2A_vext_chk_273 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_274 (by omega) (by omega)) else (if h : i < 172601 then checkRangeFast_sound ch2A_vext_chk_275 (by omega) (by omega) else (if h : i < 173549 then checkRangeFast_sound ch2A_vext_chk_276 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_277 (by omega) (by omega))))
            else
              (if h : i < 176118 then (if h : i < 174740 then checkRangeFast_sound ch2A_vext_chk_278 (by omega) (by omega) else (if h : i < 175361 then checkRangeFast_sound ch2A_vext_chk_279 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_280 (by omega) (by omega))) else (if h : i < 177017 then checkRangeFast_sound ch2A_vext_chk_281 (by omega) (by omega) else (if h : i < 177754 then checkRangeFast_sound ch2A_vext_chk_282 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_283 (by omega) (by omega))))
          else
            if h : i < 182335 then
              (if h : i < 180190 then (if h : i < 179327 then checkRangeFast_sound ch2A_vext_chk_284 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_285 (by omega) (by omega)) else (if h : i < 180945 then checkRangeFast_sound ch2A_vext_chk_286 (by omega) (by omega) else (if h : i < 181465 then checkRangeFast_sound ch2A_vext_chk_287 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_288 (by omega) (by omega))))
            else
              (if h : i < 184672 then (if h : i < 182951 then checkRangeFast_sound ch2A_vext_chk_289 (by omega) (by omega) else (if h : i < 183792 then checkRangeFast_sound ch2A_vext_chk_290 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_291 (by omega) (by omega))) else (if h : i < 184884 then checkRangeFast_sound ch2A_vext_chk_292 (by omega) (by omega) else (if h : i < 185474 then checkRangeFast_sound ch2A_vext_chk_293 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_294 (by omega) (by omega))))
        else
          if h : i < 194308 then
            if h : i < 190110 then
              (if h : i < 187971 then (if h : i < 187018 then checkRangeFast_sound ch2A_vext_chk_295 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_296 (by omega) (by omega)) else (if h : i < 188512 then checkRangeFast_sound ch2A_vext_chk_297 (by omega) (by omega) else (if h : i < 189201 then checkRangeFast_sound ch2A_vext_chk_298 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_299 (by omega) (by omega))))
            else
              (if h : i < 192162 then (if h : i < 190650 then checkRangeFast_sound ch2A_vext_chk_300 (by omega) (by omega) else (if h : i < 191542 then checkRangeFast_sound ch2A_vext_chk_301 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_302 (by omega) (by omega))) else (if h : i < 192800 then checkRangeFast_sound ch2A_vext_chk_303 (by omega) (by omega) else (if h : i < 193401 then checkRangeFast_sound ch2A_vext_chk_304 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_305 (by omega) (by omega))))
          else
            if h : i < 198507 then
              (if h : i < 196094 then (if h : i < 195184 then checkRangeFast_sound ch2A_vext_chk_306 (by omega) (by omega) else (if h : i < 195753 then checkRangeFast_sound ch2A_vext_chk_307 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_308 (by omega) (by omega))) else (if h : i < 196914 then checkRangeFast_sound ch2A_vext_chk_309 (by omega) (by omega) else (if h : i < 197684 then checkRangeFast_sound ch2A_vext_chk_310 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_311 (by omega) (by omega))))
            else
              (if h : i < 200906 then (if h : i < 199449 then checkRangeFast_sound ch2A_vext_chk_312 (by omega) (by omega) else (if h : i < 200141 then checkRangeFast_sound ch2A_vext_chk_313 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_314 (by omega) (by omega))) else (if h : i < 201867 then checkRangeFast_sound ch2A_vext_chk_315 (by omega) (by omega) else (if h : i < 202557 then checkRangeFast_sound ch2A_vext_chk_316 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_317 (by omega) (by omega))))
      else
        if h : i < 222969 then
          if h : i < 212869 then
            if h : i < 207832 then
              (if h : i < 205132 then (if h : i < 204305 then checkRangeFast_sound ch2A_vext_chk_318 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_319 (by omega) (by omega)) else (if h : i < 205940 then checkRangeFast_sound ch2A_vext_chk_320 (by omega) (by omega) else (if h : i < 206934 then checkRangeFast_sound ch2A_vext_chk_321 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_322 (by omega) (by omega))))
            else
              (if h : i < 210235 then (if h : i < 208515 then checkRangeFast_sound ch2A_vext_chk_323 (by omega) (by omega) else (if h : i < 209484 then checkRangeFast_sound ch2A_vext_chk_324 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_325 (by omega) (by omega))) else (if h : i < 211224 then checkRangeFast_sound ch2A_vext_chk_326 (by omega) (by omega) else (if h : i < 211905 then checkRangeFast_sound ch2A_vext_chk_327 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_328 (by omega) (by omega))))
          else
            if h : i < 217749 then
              (if h : i < 215266 then (if h : i < 213548 then checkRangeFast_sound ch2A_vext_chk_329 (by omega) (by omega) else (if h : i < 214445 then checkRangeFast_sound ch2A_vext_chk_330 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_331 (by omega) (by omega))) else (if h : i < 216118 then checkRangeFast_sound ch2A_vext_chk_332 (by omega) (by omega) else (if h : i < 217047 then checkRangeFast_sound ch2A_vext_chk_333 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_334 (by omega) (by omega))))
            else
              (if h : i < 220373 then (if h : i < 218581 then checkRangeFast_sound ch2A_vext_chk_335 (by omega) (by omega) else (if h : i < 219445 then checkRangeFast_sound ch2A_vext_chk_336 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_337 (by omega) (by omega))) else (if h : i < 221186 then checkRangeFast_sound ch2A_vext_chk_338 (by omega) (by omega) else (if h : i < 222183 then checkRangeFast_sound ch2A_vext_chk_339 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_340 (by omega) (by omega))))
        else
          if h : i < 232674 then
            if h : i < 227333 then
              (if h : i < 224693 then (if h : i < 223888 then checkRangeFast_sound ch2A_vext_chk_341 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_342 (by omega) (by omega)) else (if h : i < 225616 then checkRangeFast_sound ch2A_vext_chk_343 (by omega) (by omega) else (if h : i < 226530 then checkRangeFast_sound ch2A_vext_chk_344 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_345 (by omega) (by omega))))
            else
              (if h : i < 230077 then (if h : i < 228322 then checkRangeFast_sound ch2A_vext_chk_346 (by omega) (by omega) else (if h : i < 229085 then checkRangeFast_sound ch2A_vext_chk_347 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_348 (by omega) (by omega))) else (if h : i < 230927 then checkRangeFast_sound ch2A_vext_chk_349 (by omega) (by omega) else (if h : i < 231742 then checkRangeFast_sound ch2A_vext_chk_350 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_351 (by omega) (by omega))))
          else
            if h : i < 237952 then
              (if h : i < 235348 then (if h : i < 233535 then checkRangeFast_sound ch2A_vext_chk_352 (by omega) (by omega) else (if h : i < 234389 then checkRangeFast_sound ch2A_vext_chk_353 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_354 (by omega) (by omega))) else (if h : i < 236218 then checkRangeFast_sound ch2A_vext_chk_355 (by omega) (by omega) else (if h : i < 236956 then checkRangeFast_sound ch2A_vext_chk_356 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_357 (by omega) (by omega))))
            else
              (if h : i < 240471 then (if h : i < 238848 then checkRangeFast_sound ch2A_vext_chk_358 (by omega) (by omega) else (if h : i < 239553 then checkRangeFast_sound ch2A_vext_chk_359 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_360 (by omega) (by omega))) else (if h : i < 241365 then checkRangeFast_sound ch2A_vext_chk_361 (by omega) (by omega) else (if h : i < 242235 then checkRangeFast_sound ch2A_vext_chk_362 (by omega) (by omega) else checkRangeFast_sound ch2A_vext_chk_363 (by omega) (by omega))))

private theorem ch2A_init_all : ∀ i < 110, (ch2A_checkInitOne) i = true := fun i hi =>
  if h : i < 54 then
    if h : i < 24 then
      (if h : i < 12 then (if h : i < 6 then checkRangeFast_sound ch2A_init_chk_0 (by omega) (by omega) else checkRangeFast_sound ch2A_init_chk_1 (by omega) (by omega)) else (if h : i < 18 then checkRangeFast_sound ch2A_init_chk_2 (by omega) (by omega) else checkRangeFast_sound ch2A_init_chk_3 (by omega) (by omega)))
    else
      (if h : i < 36 then (if h : i < 30 then checkRangeFast_sound ch2A_init_chk_4 (by omega) (by omega) else checkRangeFast_sound ch2A_init_chk_5 (by omega) (by omega)) else (if h : i < 42 then checkRangeFast_sound ch2A_init_chk_6 (by omega) (by omega) else (if h : i < 48 then checkRangeFast_sound ch2A_init_chk_7 (by omega) (by omega) else checkRangeFast_sound ch2A_init_chk_8 (by omega) (by omega))))
  else
    if h : i < 84 then
      (if h : i < 66 then (if h : i < 60 then checkRangeFast_sound ch2A_init_chk_9 (by omega) (by omega) else checkRangeFast_sound ch2A_init_chk_10 (by omega) (by omega)) else (if h : i < 72 then checkRangeFast_sound ch2A_init_chk_11 (by omega) (by omega) else (if h : i < 78 then checkRangeFast_sound ch2A_init_chk_12 (by omega) (by omega) else checkRangeFast_sound ch2A_init_chk_13 (by omega) (by omega))))
    else
      (if h : i < 95 then (if h : i < 90 then checkRangeFast_sound ch2A_init_chk_14 (by omega) (by omega) else checkRangeFast_sound ch2A_init_chk_15 (by omega) (by omega)) else (if h : i < 100 then checkRangeFast_sound ch2A_init_chk_16 (by omega) (by omega) else (if h : i < 105 then checkRangeFast_sound ch2A_init_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2A_init_chk_18 (by omega) (by omega))))

private theorem ch2A_edge_all : ∀ i < 4534, (ch2A_checkEdgeOne) i = true := fun i hi =>
  if h : i < 2013 then
    if h : i < 845 then
      if h : i < 400 then
        if h : i < 185 then
          (if h : i < 157 then (if h : i < 100 then checkRangeFast_sound ch2A_edge_chk_0 (by omega) (by omega) else (if h : i < 150 then checkRangeFast_sound ch2A_edge_chk_1 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_2 (by omega) (by omega))) else (if h : i < 171 then (if h : i < 164 then checkRangeFast_sound ch2A_edge_chk_3 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_4 (by omega) (by omega)) else (if h : i < 178 then checkRangeFast_sound ch2A_edge_chk_5 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_6 (by omega) (by omega))))
        else
          (if h : i < 288 then (if h : i < 200 then checkRangeFast_sound ch2A_edge_chk_7 (by omega) (by omega) else (if h : i < 281 then checkRangeFast_sound ch2A_edge_chk_8 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_9 (by omega) (by omega))) else (if h : i < 310 then (if h : i < 295 then checkRangeFast_sound ch2A_edge_chk_10 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_11 (by omega) (by omega)) else (if h : i < 393 then checkRangeFast_sound ch2A_edge_chk_12 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_13 (by omega) (by omega))))
      else
        if h : i < 600 then
          (if h : i < 458 then (if h : i < 407 then checkRangeFast_sound ch2A_edge_chk_14 (by omega) (by omega) else (if h : i < 414 then checkRangeFast_sound ch2A_edge_chk_15 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_16 (by omega) (by omega))) else (if h : i < 508 then (if h : i < 501 then checkRangeFast_sound ch2A_edge_chk_17 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_18 (by omega) (by omega)) else (if h : i < 515 then checkRangeFast_sound ch2A_edge_chk_19 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_20 (by omega) (by omega))))
        else
          (if h : i < 709 then (if h : i < 673 then (if h : i < 666 then checkRangeFast_sound ch2A_edge_chk_21 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_22 (by omega) (by omega)) else (if h : i < 680 then checkRangeFast_sound ch2A_edge_chk_23 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_24 (by omega) (by omega))) else (if h : i < 831 then (if h : i < 780 then checkRangeFast_sound ch2A_edge_chk_25 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_26 (by omega) (by omega)) else (if h : i < 838 then checkRangeFast_sound ch2A_edge_chk_27 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_28 (by omega) (by omega))))
    else
      if h : i < 1341 then
        if h : i < 1057 then
          (if h : i < 936 then (if h : i < 852 then checkRangeFast_sound ch2A_edge_chk_29 (by omega) (by omega) else (if h : i < 894 then checkRangeFast_sound ch2A_edge_chk_30 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_31 (by omega) (by omega))) else (if h : i < 965 then (if h : i < 958 then checkRangeFast_sound ch2A_edge_chk_32 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_33 (by omega) (by omega)) else (if h : i < 1006 then checkRangeFast_sound ch2A_edge_chk_34 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_35 (by omega) (by omega))))
        else
          (if h : i < 1233 then (if h : i < 1134 then (if h : i < 1084 then checkRangeFast_sound ch2A_edge_chk_36 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_37 (by omega) (by omega)) else (if h : i < 1189 then checkRangeFast_sound ch2A_edge_chk_38 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_39 (by omega) (by omega))) else (if h : i < 1279 then (if h : i < 1272 then checkRangeFast_sound ch2A_edge_chk_40 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_41 (by omega) (by omega)) else (if h : i < 1334 then checkRangeFast_sound ch2A_edge_chk_42 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_43 (by omega) (by omega))))
      else
        if h : i < 1617 then
          (if h : i < 1479 then (if h : i < 1382 then checkRangeFast_sound ch2A_edge_chk_44 (by omega) (by omega) else (if h : i < 1410 then checkRangeFast_sound ch2A_edge_chk_45 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_46 (by omega) (by omega))) else (if h : i < 1549 then (if h : i < 1542 then checkRangeFast_sound ch2A_edge_chk_47 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_48 (by omega) (by omega)) else (if h : i < 1576 then checkRangeFast_sound ch2A_edge_chk_49 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_50 (by omega) (by omega))))
        else
          (if h : i < 1816 then (if h : i < 1666 then (if h : i < 1630 then checkRangeFast_sound ch2A_edge_chk_51 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_52 (by omega) (by omega)) else (if h : i < 1720 then checkRangeFast_sound ch2A_edge_chk_53 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_54 (by omega) (by omega))) else (if h : i < 1930 then (if h : i < 1904 then checkRangeFast_sound ch2A_edge_chk_55 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_56 (by omega) (by omega)) else (if h : i < 1987 then checkRangeFast_sound ch2A_edge_chk_57 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_58 (by omega) (by omega))))
  else
    if h : i < 3387 then
      if h : i < 2634 then
        if h : i < 2303 then
          (if h : i < 2143 then (if h : i < 2075 then checkRangeFast_sound ch2A_edge_chk_59 (by omega) (by omega) else (if h : i < 2101 then checkRangeFast_sound ch2A_edge_chk_60 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_61 (by omega) (by omega))) else (if h : i < 2215 then (if h : i < 2177 then checkRangeFast_sound ch2A_edge_chk_62 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_63 (by omega) (by omega)) else (if h : i < 2255 then checkRangeFast_sound ch2A_edge_chk_64 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_65 (by omega) (by omega))))
        else
          (if h : i < 2462 then (if h : i < 2384 then checkRangeFast_sound ch2A_edge_chk_66 (by omega) (by omega) else (if h : i < 2451 then checkRangeFast_sound ch2A_edge_chk_67 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_68 (by omega) (by omega))) else (if h : i < 2583 then (if h : i < 2557 then checkRangeFast_sound ch2A_edge_chk_69 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_70 (by omega) (by omega)) else (if h : i < 2590 then checkRangeFast_sound ch2A_edge_chk_71 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_72 (by omega) (by omega))))
      else
        if h : i < 3007 then
          (if h : i < 2762 then (if h : i < 2685 then checkRangeFast_sound ch2A_edge_chk_73 (by omega) (by omega) else (if h : i < 2755 then checkRangeFast_sound ch2A_edge_chk_74 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_75 (by omega) (by omega))) else (if h : i < 2862 then (if h : i < 2769 then checkRangeFast_sound ch2A_edge_chk_76 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_77 (by omega) (by omega)) else (if h : i < 2927 then checkRangeFast_sound ch2A_edge_chk_78 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_79 (by omega) (by omega))))
        else
          (if h : i < 3258 then (if h : i < 3151 then (if h : i < 3058 then checkRangeFast_sound ch2A_edge_chk_80 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_81 (by omega) (by omega)) else (if h : i < 3217 then checkRangeFast_sound ch2A_edge_chk_82 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_83 (by omega) (by omega))) else (if h : i < 3325 then (if h : i < 3302 then checkRangeFast_sound ch2A_edge_chk_84 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_85 (by omega) (by omega)) else (if h : i < 3363 then checkRangeFast_sound ch2A_edge_chk_86 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_87 (by omega) (by omega))))
    else
      if h : i < 3980 then
        if h : i < 3602 then
          (if h : i < 3465 then (if h : i < 3426 then checkRangeFast_sound ch2A_edge_chk_88 (by omega) (by omega) else (if h : i < 3443 then checkRangeFast_sound ch2A_edge_chk_89 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_90 (by omega) (by omega))) else (if h : i < 3544 then (if h : i < 3494 then checkRangeFast_sound ch2A_edge_chk_91 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_92 (by omega) (by omega)) else (if h : i < 3566 then checkRangeFast_sound ch2A_edge_chk_93 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_94 (by omega) (by omega))))
        else
          (if h : i < 3827 then (if h : i < 3659 then (if h : i < 3624 then checkRangeFast_sound ch2A_edge_chk_95 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_96 (by omega) (by omega)) else (if h : i < 3750 then checkRangeFast_sound ch2A_edge_chk_97 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_98 (by omega) (by omega))) else (if h : i < 3915 then (if h : i < 3874 then checkRangeFast_sound ch2A_edge_chk_99 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_100 (by omega) (by omega)) else (if h : i < 3921 then checkRangeFast_sound ch2A_edge_chk_101 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_102 (by omega) (by omega))))
      else
        if h : i < 4214 then
          (if h : i < 4092 then (if h : i < 4027 then checkRangeFast_sound ch2A_edge_chk_103 (by omega) (by omega) else (if h : i < 4060 then checkRangeFast_sound ch2A_edge_chk_104 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_105 (by omega) (by omega))) else (if h : i < 4155 then (if h : i < 4137 then checkRangeFast_sound ch2A_edge_chk_106 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_107 (by omega) (by omega)) else (if h : i < 4184 then checkRangeFast_sound ch2A_edge_chk_108 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_109 (by omega) (by omega))))
        else
          (if h : i < 4357 then (if h : i < 4303 then (if h : i < 4245 then checkRangeFast_sound ch2A_edge_chk_110 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_111 (by omega) (by omega)) else (if h : i < 4316 then checkRangeFast_sound ch2A_edge_chk_112 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_113 (by omega) (by omega))) else (if h : i < 4434 then (if h : i < 4369 then checkRangeFast_sound ch2A_edge_chk_114 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_115 (by omega) (by omega)) else (if h : i < 4476 then checkRangeFast_sound ch2A_edge_chk_116 (by omega) (by omega) else checkRangeFast_sound ch2A_edge_chk_117 (by omega) (by omega))))

theorem ch2A_closedOK (iid : Nat) : (ch2A_table iid).closedOK = true := by
  unfold ch2A_table ch2A_nodePool
  apply mkFixTableV2_closedOK ch2A_vecs0 ch2A_pools0 ch2A_stbl_all ch2A_vst_all ch2A_pe_all
  intro g1 hg1
  have hc : ch2A_clusterOf iid < ch2A_K := Nat.mod_lt _ (by decide)
  have hidx : ch2A_clusterOf iid * ch2A_NG + g1 < ch2A_K * ch2A_NG := by
    have h1 : (ch2A_clusterOf iid + 1) * ch2A_NG ≤ ch2A_K * ch2A_NG := Nat.mul_le_mul_right ch2A_NG hc
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hn := ch2A_node_all (ch2A_clusterOf iid * ch2A_NG + g1) hidx
  unfold ch2A_checkNodeAll at hn
  have hdiv : (ch2A_clusterOf iid * ch2A_NG + g1) / ch2A_NG = ch2A_clusterOf iid := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < ch2A_NG), Nat.div_eq_of_lt hg1, Nat.add_zero]
  have hmod : (ch2A_clusterOf iid * ch2A_NG + g1) % ch2A_NG = g1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg1]
  simpa only [hdiv, hmod] using hn

private lemma ch2A_stateCode_inj {k1 k2 : Nat} {s1 s2 : FrozenState} {a1 a2 b1 b2 f1 f2 : Nat} {o1 o2 : Bool}
    (hpp1 : s1.prevPrev ≠ .st3) (hpp2 : s2.prevPrev ≠ .st3)
    (hp1 : s1.prev ≠ .st3) (hp2 : s2.prev ≠ .st3)
    (hc1 : Cap2CntInv s1) (hc2 : Cap2CntInv s2)
    (hag1 : -1 ≤ s1.age ∧ s1.age ≤ 2) (hag2 : -1 ≤ s2.age ∧ s2.age ≤ 2)
    (ha1 : a1 < 3) (ha2 : a2 < 3) (hb1 : b1 < 6) (hb2 : b2 < 6) (hf1 : f1 < 5) (hf2 : f2 < 5)
    (heq : ch2A_stateCode k1 s1 a1 b1 f1 o1 = ch2A_stateCode k2 s2 a2 b2 f2 o2) :
    k1 = k2 ∧ s1 = s2 ∧ a1 = a2 ∧ b1 = b2 ∧ f1 = f2 ∧ o1 = o2 := by
  unfold ch2A_stateCode at heq; dsimp only at heq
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
  set bo1 : Nat := if o1 then 1 else 0; have hbo1 : bo1 < 2 := by dsimp [bo1]; cases o1 <;> decide
  set bo2 : Nat := if o2 then 1 else 0; have hbo2 : bo2 < 2 := by dsimp [bo2]; cases o2 <;> decide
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
  have hb : b1 = b2 := by omega
  have hf : f1 = f2 := by omega
  have hbo : bo1 = bo2 := by omega
  obtain ⟨hrc, hrt, hh6⟩ := cap2CntIdx_inj hc1 hc2 hcnt
  have hm : s1.merged = s2.merged := by revert hbm; dsimp only [bm1, bm2]; cases s1.merged <;> cases s2.merged <;> decide
  have hrn : s1.reqNext = s2.reqNext := by revert hbr; dsimp only [br1, br2]; cases s1.reqNext <;> cases s2.reqNext <;> decide
  have hlb : s1.leftBusy = s2.leftBusy := by revert hbl; dsimp only [bl1, bl2]; cases s1.leftBusy <;> cases s2.leftBusy <;> decide
  have ho : o1 = o2 := by revert hbo; dsimp only [bo1, bo2]; cases o1 <;> cases o2 <;> decide
  rcases s1 with ⟨x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11⟩
  rcases s2 with ⟨y1,y2,y3,y4,y5,y6,y7,y8,y9,y10,y11⟩
  dsimp only at hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  subst hk ha hb hf ho hpp_eq hp_eq hm hrn hrc hrt hh6 hlb hox hag har
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma ch2A_min_ageStep_capAge (s : FrozenState) :
    min (capAge s).ageStep 2 = min s.ageStep 2 := by
  unfold FrozenState.ageStep; rw [capAge_total]
  split_ifs
  · dsimp only [capAge]; omega
  · rfl

private lemma ch2A_capAge_entry_rel (s : FrozenState) (k : Nat) (c : V10ColState) :
    let e1 := frozenEntry s k c
    let e2 := frozenEntry (capAge s) k c
    e2.add = e1.add ∧ e2.busy = e1.busy ∧ min e2.age 2 = min e1.age 2 := by
  dsimp only; unfold frozenEntry
  have h1 : (capAge s).inOneX = s.inOneX := rfl
  have h2 : (capAge s).leftBusy = s.leftBusy := rfl
  have h3 : (capAge s).reqNext = s.reqNext := rfl
  have h4 : (capAge s).prevPrev = s.prevPrev := rfl
  have h5 : (capAge s).prev = s.prev := rfl
  have h6 : (capAge s).atR = s.atR := rfl
  have hag := ch2A_min_ageStep_capAge s
  simp only [h1, h2, h3, h4, h5, h6]; split_ifs <;> simp_all

private lemma ch2A_frozenNormalize_capAge (cap : Nat) (u v : FrozenState)
    (hpp : v.prevPrev = u.prevPrev) (hp : v.prev = u.prev)
    (hm : v.merged = u.merged) (hrn : v.reqNext = u.reqNext)
    (hrc : v.rClosed = u.rClosed) (hrt : v.rTele = u.rTele) (hh6 : v.has60 = u.has60)
    (hlb : v.leftBusy = u.leftBusy) (hox : v.inOneX = u.inOneX)
    (hag : min v.age 2 = min u.age 2) (har : v.atR = u.atR) :
    capAge (frozenNormalize cap v) = capAge (frozenNormalize cap u) := by
  rcases u with ⟨pp1, p1, m1, rn1, rc1, rt1, h61, lb1, ox1, ag1, ar1⟩
  rcases v with ⟨pp2, p2, m2, rn2, rc2, rt2, h62, lb2, ox2, ag2, ar2⟩
  dsimp only at hpp hp hm hrn hrc hrt hh6 hlb hox hag har
  subst hpp hp hm hrn hrc hrt hh6 hlb hox har
  unfold capAge frozenNormalize; dsimp only
  split_ifs <;> simp only [hag]

private lemma ch2A_frozenBranches_map_entry {s₁ s₂ : FrozenState} {k : Nat} {c : V10ColState}
    (hpp : s₂.prevPrev = s₁.prevPrev) (hp : s₂.prev = s₁.prev) (har : s₂.atR = s₁.atR)
    (hadd : (frozenEntry s₂ k c).add = (frozenEntry s₁ k c).add)
    (hage : min (frozenEntry s₂ k c).age 2 = min (frozenEntry s₁ k c).age 2)
    {b0 : FrozenBranch} (hb0 : b0 ∈ frozenBranches s₁ k c) :
    ∃ b' ∈ frozenBranches s₂ k c,
      b'.budget = b0.budget ∧ b'.uS = b0.uS ∧ b'.uR = b0.uR ∧
      b'.reqNext = b0.reqNext ∧ b'.closeNow = b0.closeNow ∧
      b'.addTele = b0.addTele ∧ b'.set60 = b0.set60 ∧
      b'.atR = b0.atR ∧ min b'.age 2 = min b0.age 2 ∧
      ((frozenEntry s₂ k c).busy = (frozenEntry s₁ k c).busy → b'.busy = b0.busy) := by
  unfold frozenBranches at hb0 ⊢
  rw [hpp, hp, har]; dsimp only at hb0 ⊢
  generalize frozenEntry s₁ k c = e1 at hadd hage hb0 ⊢
  generalize frozenEntry s₂ k c = e2 at hadd hage ⊢
  by_cases hc0 : c = .st0
  · simp only [hc0, ↓reduceIte, List.mem_singleton] at hb0 ⊢
    subst hb0; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp only [hc0, ↓reduceIte] at hb0 ⊢
  by_cases hc3 : c = .st3
  · simp only [hc3, ↓reduceIte] at hb0 ⊢
    split_ifs at hb0 ⊢
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0
      rcases hb0 with rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => by simp [h]⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, by simp [hadd], rfl, rfl, rfl, fun h => by simp [h]⟩
    · simp only [List.mem_singleton] at hb0; subst hb0
      exact ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => by simp [h]⟩
  simp only [hc3, ↓reduceIte] at hb0 ⊢
  by_cases hp3 : s₁.prev = .st3
  · simp only [hp3, ↓reduceIte] at hb0 ⊢
    split_ifs at hb0 ⊢
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb0
      rcases hb0 with rfl | rfl
      · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, rfl, rfl, rfl, by simp [hadd], rfl, rfl, rfl, fun h => by simp [h]⟩
    · simp only [List.mem_singleton] at hb0; subst hb0
      exact ⟨_, List.mem_singleton_self _, rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => by simp [h]⟩
  simp only [hp3, ↓reduceIte] at hb0 ⊢
  by_cases h22 : s₁.prev = .st2 ∧ c = .st2
  · simp only [h22] at hb0 ⊢
    by_cases he : e1.add = 0
    · have he2 : e2.add = 0 := hadd.trans he
      simp [he, he2] at hb0 ⊢
      rcases hb0 with rfl | rfl | rfl
      · left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hage, fun h => h⟩
      · right; left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [h]⟩
      · right; right; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [h]⟩
    · have he2 : ¬ e2.add = 0 := fun h => he (hadd.symm.trans h)
      simp [he, he2] at hb0 ⊢
      subst hb0; exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp only [h22, ↓reduceIte] at hb0 ⊢
  by_cases h1r2 : s₁.prev = .st1R ∧ c = .st2
  · simp only [h1r2] at hb0 ⊢
    by_cases hpp2 : s₁.prevPrev = .st2
    · simp only [hpp2, ↓reduceIte] at hb0 ⊢
      by_cases he : e1.add = 0
      · have he2 : e2.add = 0 := hadd.trans he
        simp [he, he2] at hb0 ⊢
        rcases hb0 with rfl | rfl
        · left; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hage, fun h => h⟩
        · right; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => by simp [h]⟩
      · have he2 : ¬ e2.add = 0 := fun h => he (hadd.symm.trans h)
        simp [he, he2] at hb0 ⊢
        subst hb0; exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
    · simp [hpp2] at hb0 ⊢
      subst hb0; exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp only [h1r2, ↓reduceIte] at hb0 ⊢
  by_cases h21l : s₁.prev = .st2 ∧ c = .st1L
  · simp [h21l] at hb0 ⊢
    rcases hb0 with rfl | rfl
    · left; exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
    · right; exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp only [h21l, ↓reduceIte] at hb0 ⊢
  by_cases h1r1l : s₁.prev = .st1R ∧ c = .st1L
  · simp [h1r1l] at hb0 ⊢; subst hb0
    exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩
  simp [h1r1l] at hb0 ⊢; subst hb0
  exact ⟨rfl, rfl, rfl, rfl, rfl, hadd, rfl, rfl, hage, fun h => h⟩

private lemma ch2A_capAge_lift {s s' : FrozenState} {k : Nat} {c : V10ColState} {b : FrozenBranch}
    (htr : (b, s') ∈ frozenTransitions 2 s k c) :
    ∃ b' s'', (b', s'') ∈ frozenTransitions 2 (capAge s) k c ∧
      b'.params (capAge s) c = b.params s c ∧
      b'.budget = b.budget ∧ b'.addTele = b.addTele ∧ b'.set60 = b.set60 ∧ b'.atR = b.atR ∧
      capAge s'' = capAge s' := by
  unfold frozenTransitions at htr ⊢
  have hcm : frozenCompatible (capAge s) c = frozenCompatible s c := rfl
  rw [hcm]
  split_ifs at htr with hcomp
  · simp only [hcomp, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq] at htr ⊢
    obtain ⟨b0, ⟨hb0, hbud0⟩, hpair⟩ := htr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨hadd, hbusy, hage⟩ := ch2A_capAge_entry_rel s k c
    obtain ⟨b', hb', h1, h2, h3, h4, h5, h6, h7, h9, h10, h8f⟩ :=
      ch2A_frozenBranches_map_entry (s₁ := s) (s₂ := capAge s) rfl rfl rfl hadd hage hb0
    have h8 := h8f hbusy
    have hrc : (frozenAdvance (capAge s) k c b').rClosed = (frozenAdvance s k c b0).rClosed := by
      unfold frozenAdvance; simp only [capAge_total]; rfl
    have hrt : (frozenAdvance (capAge s) k c b').rTele = (frozenAdvance s k c b0).rTele := by
      unfold frozenAdvance; simp [h6, capAge]
    have hh6 : (frozenAdvance (capAge s) k c b').has60 = (frozenAdvance s k c b0).has60 := by
      by_cases hc0 : c = .st0 <;> simp [frozenAdvance, hc0, h7, capAge]
    refine ⟨b', frozenNormalize 2 (frozenAdvance (capAge s) k c b'), ⟨b', ⟨hb', ?_⟩, rfl⟩, ?_, h1, h6, h7, h9, ?_⟩
    · unfold FrozenState.total at hbud0 ⊢; rw [hrc, hrt, hh6]; exact hbud0
    · unfold FrozenBranch.params; simp only [h1, h2, h3, h5]; rfl
    · apply ch2A_frozenNormalize_capAge 2 (frozenAdvance s k c b0) (frozenAdvance (capAge s) k c b')
        rfl rfl (by simp [frozenAdvance, h1]) (by simp [frozenAdvance, h4]) hrc hrt hh6
        (by simp [frozenAdvance, h8]) rfl (by simp [frozenAdvance, h10]) (by simp [frozenAdvance, h9])
  · simp at htr

theorem ch2A_decode_state {k : Nat} {s : FrozenState} {aux ba fa : Nat} {ox3 : Bool}
    (hlt : ch2A_gidOf k s aux ba fa ox3 < ch2A_NG)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) (haux : aux < 3) (hba : ba < 6) (hfa : fa < 5) :
    let g := ch2A_gidOf k s aux ba fa ox3
    k = ch2A_gK.get g ∧ capAge s = ch2A_gFS.get g ∧ aux = ch2A_gAux.get g ∧
    ba = ch2A_gBA.get g ∧ fa = ch2A_gFA.get g ∧ ox3 = ch2A_gOx3.get g := by
  unfold ch2A_gidOf at hlt
  by_cases h3 : (s.prevPrev == .st3 || s.prev == .st3) = true
  · simp [h3] at hlt
  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hlt
    have hpp : s.prevPrev ≠ .st3 := by intro h; exact h3 (by simp [h])
    have hp : s.prev ≠ .st3 := by intro h; exact h3 (by simp [h])
    set g := bsearchT16_24 ch2A_gCode ch2A_NG (ch2A_stateCode k s aux ba fa ox3)
    have hg_eq : ch2A_gidOf k s aux ba fa ox3 = g := by unfold ch2A_gidOf; simp [h3, g]
    dsimp only; rw [hg_eq]
    have hinv := bsearchT16_24_sound hlt
    have hm := ch2A_meta_all g hlt; unfold ch2A_checkMetaOne at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hm
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hpp'⟩, hp'⟩, hcntb'⟩, haglo'⟩, haghi'⟩, haux'⟩, hba'⟩, hfa'⟩, hceq'⟩ := hm.1
    have hcnt' := cap2CntInv_of_bool hcntb'
    have hcode_ca : ch2A_stateCode k (capAge s) aux ba fa ox3 = ch2A_stateCode k s aux ba fa ox3 := by
      unfold ch2A_stateCode capAge cap2CntIdx; dsimp only
      have hmin : min (min s.age 2) 2 = min s.age 2 := by omega
      rw [hmin]
    have hcd : ch2A_stateCode k (capAge s) aux ba fa ox3 =
        ch2A_stateCode (ch2A_gK.get g) (ch2A_gFS.get g) (ch2A_gAux.get g) (ch2A_gBA.get g) (ch2A_gFA.get g) (ch2A_gOx3.get g) := by
      rw [hcode_ca, ← hinv, ← hceq']
    exact ch2A_stateCode_inj hpp hpp' hp hp' (cap2CntInv_capAge hcnt) hcnt' (by unfold capAge; dsimp; omega) ⟨haglo', haghi'⟩ haux haux' hba hba' hfa hfa' hcd

theorem ch2A_step_mem {iid k : Nat} {s s' : FrozenState} {c : V10ColState} {b : FrozenBranch}
    {aux ba fa : Nat} {ox3 : Bool}
    (hlt : ch2A_gidOf k s aux ba fa ox3 < ch2A_NG)
    (hk_lt : k < 39) (hc : c ≠ .st3)
    (hcnt : Cap2CntInv s) (hag : -1 ≤ s.age) (haux : aux < 3) (hba : ba < 6) (hfa : fa < 5)
    (htr : (b, s') ∈ frozenTransitions 2 s (k + 2) c)
    (hallow : ch2A_stepAllowed s c b ba fa ox3 = true)
    (hkeep : !((23 ≤ k + 1 && s'.leftBusy) || (37 ≤ k + 1 && s'.total == 2 && ch2A_nextAux k s s' c b aux == 0)) = true) :
    let aux' := ch2A_nextAux k s s' c b aux
    let ba' := ch2A_nextBAge s' c b ba
    let fa' := ch2A_nextFAge s' c b fa
    let ox3' := ch2A_nextOx3 s s' c ba ox3
    ch2A_gidOf (k + 1) s' aux' ba' fa' ox3' < ch2A_NG ∧
    (Cap2CntInv s' ∧ -1 ≤ s'.age ∧ aux' < 3 ∧ ba' < 6 ∧ fa' < 5) ∧
    (ch2A_gidOf k s aux ba fa ox3, ch2A_gidOf (k + 1) s' aux' ba' fa' ox3', b.params s c) ∈ (ch2A_table iid).edges := by
  obtain ⟨hk_eq, hs_eq, haux_eq, hba_eq, hfa_eq, hox3_eq⟩ := ch2A_decode_state hlt hcnt hag haux hba hfa
  set g := ch2A_gidOf k s aux ba fa ox3
  have hm := ch2A_meta_all g hlt; unfold ch2A_checkMetaOne at hm
  simp only [Bool.and_eq_true] at hm
  have hsteps := hm.2
  have hkg_lt : ch2A_gK.get g < 39 := by omega
  simp only [hkg_lt, ↓reduceIte] at hsteps
  obtain ⟨hcnt', _⟩ := cap2CntInv_of_frozenTransitions2 htr
  have hage' := frozenTransitions_age_ge_neg1 hag htr
  have haux' : ch2A_nextAux k s s' c b aux < 3 := by unfold ch2A_nextAux; dsimp only; split_ifs <;> omega
  have hba' : ch2A_nextBAge s' c b ba < 6 := by unfold ch2A_nextBAge ch2A_bStep; split_ifs <;> omega
  have hfa' : ch2A_nextFAge s' c b fa < 5 := by unfold ch2A_nextFAge ch2A_fStep; split_ifs <;> omega
  obtain ⟨b', s'', htr_ca, hpar_eq, hbud_eq, hadd_eq, hs60_eq, har_eq, hca_eq⟩ := ch2A_capAge_lift htr
  have htr' : (b', s'') ∈ frozenTransitions 2 (ch2A_gFS.get g) (ch2A_gK.get g + 2) c := by
    rw [← hk_eq, ← hs_eq]; exact htr_ca
  have h1 := List.all_eq_true.mp hsteps c (mem_allCols5 hc)
  have h2 := List.all_eq_true.mp h1 (b', s'') htr'
  have hallow' : ch2A_stepAllowed (ch2A_gFS.get g) c b' (ch2A_gBA.get g) (ch2A_gFA.get g) (ch2A_gOx3.get g) = true := by
    rw [← hs_eq, ← hba_eq, ← hfa_eq, ← hox3_eq]
    unfold ch2A_stepAllowed at hallow ⊢; dsimp only [capAge] at hallow ⊢
    rw [hbud_eq, hs60_eq, har_eq]; exact hallow
  have htot'' : s''.total = s'.total := by
    have := congrArg FrozenState.total hca_eq; simpa only [capAge_total] using this
  have hlb'' : s''.leftBusy = s'.leftBusy := by simpa [capAge] using congrArg FrozenState.leftBusy hca_eq
  have hrc'' : s''.rClosed = s'.rClosed := by simpa [capAge] using congrArg FrozenState.rClosed hca_eq
  have haux_eq' : ch2A_nextAux (ch2A_gK.get g) (ch2A_gFS.get g) s'' c b' (ch2A_gAux.get g) = ch2A_nextAux k s s' c b aux := by
    rw [← hk_eq, ← hs_eq, ← haux_eq]; unfold ch2A_nextAux; dsimp only
    rw [htot'', capAge_total, hbud_eq]
    have hage2 : decide (2 ≤ (capAge s).age) = decide (2 ≤ s.age) := decide_eq_decide.mpr (by unfold capAge; dsimp; omega)
    rw [hage2]; rfl
  have hba_eq' : ch2A_nextBAge s'' c b' (ch2A_gBA.get g) = ch2A_nextBAge s' c b ba := by
    rw [← hba_eq]; unfold ch2A_nextBAge; rw [hrc'', hs60_eq]
  have hfa_eq' : ch2A_nextFAge s'' c b' (ch2A_gFA.get g) = ch2A_nextFAge s' c b fa := by
    rw [← hfa_eq]; unfold ch2A_nextFAge; rw [hrc'', hadd_eq, hs60_eq]
  have hox3_eq' : ch2A_nextOx3 (ch2A_gFS.get g) s'' c (ch2A_gBA.get g) (ch2A_gOx3.get g) = ch2A_nextOx3 s s' c ba ox3 := by
    rw [← hs_eq, ← hba_eq, ← hox3_eq]; unfold ch2A_nextOx3; rw [hrc'']; rfl
  have hkeep' : ((23 ≤ ch2A_gK.get g + 1 && s''.leftBusy) || (37 ≤ ch2A_gK.get g + 1 && s''.total == 2 && ch2A_nextAux (ch2A_gK.get g) (ch2A_gFS.get g) s'' c b' (ch2A_gAux.get g) == 0)) = false := by
    rw [haux_eq', ← hk_eq, hlb'', htot'']
    simpa only [Bool.not_eq_true', Bool.decide_eq_true] using hkeep
  simp only [hallow', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hkeep', Bool.and_eq_true, decide_eq_true_eq] at h2
  have hgid_eq : ch2A_gidOf (k + 1) s' (ch2A_nextAux k s s' c b aux) (ch2A_nextBAge s' c b ba) (ch2A_nextFAge s' c b fa) (ch2A_nextOx3 s s' c ba ox3) =
      ch2A_gidOf (ch2A_gK.get g + 1) s'' (ch2A_nextAux (ch2A_gK.get g) (ch2A_gFS.get g) s'' c b' (ch2A_gAux.get g)) (ch2A_nextBAge s'' c b' (ch2A_gBA.get g)) (ch2A_nextFAge s'' c b' (ch2A_gFA.get g)) (ch2A_nextOx3 (ch2A_gFS.get g) s'' c (ch2A_gBA.get g) (ch2A_gOx3.get g)) := by
    rw [haux_eq', hba_eq', hfa_eq', hox3_eq', ← hk_eq]
    have hpp_e : s''.prevPrev = s'.prevPrev := by simpa [capAge] using congrArg FrozenState.prevPrev hca_eq
    have hp_e : s''.prev = s'.prev := by simpa [capAge] using congrArg FrozenState.prev hca_eq
    have hcode_e : ch2A_stateCode (k + 1) s' (ch2A_nextAux k s s' c b aux) (ch2A_nextBAge s' c b ba) (ch2A_nextFAge s' c b fa) (ch2A_nextOx3 s s' c ba ox3) =
        ch2A_stateCode (k + 1) s'' (ch2A_nextAux k s s' c b aux) (ch2A_nextBAge s' c b ba) (ch2A_nextFAge s' c b fa) (ch2A_nextOx3 s s' c ba ox3) := by
      have hca_code : ∀ x : FrozenState, ch2A_stateCode (k + 1) (capAge x) (ch2A_nextAux k s s' c b aux) (ch2A_nextBAge s' c b ba) (ch2A_nextFAge s' c b fa) (ch2A_nextOx3 s s' c ba ox3) =
          ch2A_stateCode (k + 1) x (ch2A_nextAux k s s' c b aux) (ch2A_nextBAge s' c b ba) (ch2A_nextFAge s' c b fa) (ch2A_nextOx3 s s' c ba ox3) := by
        intro x; unfold ch2A_stateCode capAge cap2CntIdx; dsimp only
        have hmin : min (min x.age 2) 2 = min x.age 2 := by omega
        rw [hmin]
      rw [← hca_code s', ← hca_code s'', hca_eq]
    unfold ch2A_gidOf; rw [hpp_e, hp_e, hcode_e]
  refine ⟨hgid_eq ▸ h2.1, ⟨hcnt', hage', haux', hba', hfa'⟩, ?_⟩
  obtain ⟨er, her_mem, her_ok⟩ := List.any_eq_true.mp h2.2
  simp only [Bool.and_eq_true, beq_iff_eq] at her_ok
  have her_eq : er = (ch2A_gidOf (k + 1) s' (ch2A_nextAux k s s' c b aux) (ch2A_nextBAge s' c b ba) (ch2A_nextFAge s' c b fa) (ch2A_nextOx3 s s' c ba ox3), er.2) := Prod.ext (her_ok.1.trans hgid_eq.symm) rfl
  have hmem' := her_eq ▸ her_mem
  have hp_eq : ch2A_rcps.get er.2 = b.params s c := by rw [her_ok.2, ← hs_eq, hpar_eq]
  rw [← hp_eq]; exact mkFixTableV2_mem_edges hlt hmem'

theorem ch2A_init_std {iid : Nat} (hi : iid < ch2A_Ninp)
    {P13 : List DP13} {tL_in : Bool} (hpin : poolGet (ch2A_inpPin.get iid) = (.std P13, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let g0 := ch2A_gidOf 0 (frozenInit c1) 0 0 0 false
    g0 < ch2A_NG ∧
    poolLeBool DP10.leBool ((ch2A_table iid).poolAt g0)
      (poolInitRunFromFrontier tL_in tL_in c1.hasL c1.qExt
        (poolPrepNonM1 tL_in true (ch2A_inpFirst.get iid) (ch2A_inpEm.get iid) P13)) = true := by
  have hc := ch2A_init_all iid hi; unfold ch2A_checkInitOne at hc
  have hmem : c1 ∈ ([V10ColState.st2, .st1R, .st1X, .st0] : List V10ColState) := by clear * - h1 h3; cases c1 <;> simp_all
  have h1' := List.all_eq_true.mp hc c1 hmem
  rw [Bool.and_eq_true, decide_eq_true_eq] at h1'
  refine ⟨h1'.1, ?_⟩
  rw [ch2A_table, mkFixTableV2_poolAt h1'.1]
  by_cases h0 : ch2A_nodePool iid (ch2A_gidOf 0 (frozenInit c1) 0 0 0 false) = 0
  · rw [h0, ch2A_pools0]; exact poolLeBool_sink_poolI ch2A_vecs0 _
  · have h2 := h1'.2; simp only [beq_iff_eq, h0, ↓reduceIte, hpin] at h2
    have hlift : ∀ f : DP13 → DP10,
        P13.all (fun d => (ch2A_pools.get (ch2A_nodePool iid (ch2A_gidOf 0 (frozenInit c1) 0 0 0 false))).any (fun vid => DP10.leBool (decodeVecI ch2A_stMap (ch2A_vecs.get vid)) (f d))) = true →
        P13.all (fun d => (decodePoolI ch2A_stMap ch2A_vecs (ch2A_pools.get (ch2A_nodePool iid (ch2A_gidOf 0 (frozenInit c1) 0 0 0 false)))).any (fun w => DP10.leBool w (f d))) = true := by
      intro f hf; rw [List.all_eq_true]; intro d hd
      obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp hf d hd)
      rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI ch2A_stMap (ch2A_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, hle⟩
    have hch0 : ∀ d : DP13, (if tL_in = true then d.chargeXp 0 else d) = d := fun d => by cases tL_in <;> rfl
    simp only [hch0] at h2
    unfold poolPrepNonM1
    simp only [Bool.not_true, Bool.and_false]
    cases hcl : (!ch2A_inpFirst.get iid && ch2A_inpEm.get iid != 1)
    · simp only [hcl, Bool.false_eq_true, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier; apply poolLeBool_paretoMap_fast_dp10; exact hlift _ h2
    · simp only [hcl, ↓reduceIte] at h2 ⊢; unfold poolInitRunFromFrontier poolCloseS13; apply poolLeBool_paretoMap2_fast; exact hlift _ h2

theorem ch2A_init_m1 {iid : Nat} (hi : iid < ch2A_Ninp)
    {P14 : List DP14} {tL_in : Bool} (hpin : poolGet (ch2A_inpPin.get iid) = (.m1 P14, tL_in))
    (c1 : V10ColState) (h1 : c1 ≠ .st1L) (h3 : c1 ≠ .st3) :
    let g0 := ch2A_gidOf 0 (frozenInit c1) 0 0 0 false
    g0 < ch2A_NG ∧
    poolLeBool DP10.leBool ((ch2A_table iid).poolAt g0)
      (poolInitRunFromM1 (ch2A_inpEm.get iid == 2) c1.hasL (decide (c1 = .st2)) c1.qExt
        (if c1 = .st2 then 1 else 2) P14) = true := by
  have hc := ch2A_init_all iid hi; unfold ch2A_checkInitOne at hc
  have hmem : c1 ∈ ([V10ColState.st2, .st1R, .st1X, .st0] : List V10ColState) := by clear * - h1 h3; cases c1 <;> simp_all
  have h1' := List.all_eq_true.mp hc c1 hmem
  rw [Bool.and_eq_true, decide_eq_true_eq] at h1'
  refine ⟨h1'.1, ?_⟩
  rw [ch2A_table, mkFixTableV2_poolAt h1'.1]
  by_cases h0 : ch2A_nodePool iid (ch2A_gidOf 0 (frozenInit c1) 0 0 0 false) = 0
  · rw [h0, ch2A_pools0]; exact poolLeBool_sink_poolI ch2A_vecs0 _
  · have h2 := h1'.2; simp only [beq_iff_eq, h0, ↓reduceIte, hpin] at h2
    have his2 : (c1 == V10ColState.st2) = decide (c1 = .st2) := by cases c1 <;> rfl
    simp only [his2] at h2; unfold poolInitRunFromM1; apply poolLeBool_paretoMap_fast_dp10
    rw [List.all_eq_true]; intro d hd
    obtain ⟨vid, hvid, hle⟩ := List.any_eq_true.mp (List.all_eq_true.mp h2 d hd)
    rw [List.any_eq_true]; unfold decodePoolI; exact ⟨decodeVecI ch2A_stMap (ch2A_vecs.get vid), List.mem_map.mpr ⟨vid, hvid, rfl⟩, hle⟩

private lemma ch2A_extByVExt_sound {kind p1 pout : Nat} {s : FrozenState}
    (hk : kind ≤ 2) (hpout : pout < ch2A_NoutMax)
    (hcov : checkPoolExtByVExt ch2A_Mv ch2A_pools ch2A_vExt (ch2A_specId kind s) p1 pout = true) :
    (kind = 0 → poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0
        (decodePoolI ch2A_stMap ch2A_vecs (ch2A_pools.get p1))) = true) ∧
    (kind = 1 → poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false true 0
        (decodePoolI ch2A_stMap ch2A_vecs (ch2A_pools.get p1))) = true) ∧
    (kind = 2 → poolLeBool DP13.leBool (poolGetStd13 pout)
      (poolExtractRunToM1In true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false
        (decodePoolI ch2A_stMap ch2A_vecs (ch2A_pools.get p1))) = true) := by
  have hpout_ok := ch2A_outPool_all pout hpout; unfold ch2A_checkOutPoolOne at hpout_ok
  set sp := ch2A_specId kind s
  have hsp_all : ∀ k ≤ 2, ∀ b0 b1 b2 b3 : Bool,
      let sp' := (((k * 2 + (if b0 then 1 else 0)) * 2 + (if b1 then 1 else 0)) * 2 + (if b2 then 1 else 0)) * 2 + (if b3 then 1 else 0)
      sp' < 48 ∧ ((sp' % 2) == 1) = b3 ∧ (((sp' / 2) % 2) == 1) = b2 ∧ ((((sp' / 2) / 2) % 2) == 1) = b1 ∧
      (((((sp' / 2) / 2) / 2) % 2) == 1) = b0 ∧ ((((sp' / 2) / 2) / 2) / 2) = k := by
    intro k hk' b0 b1 b2 b3
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  obtain ⟨hsp_lt, h3, h2, h1, h0, hkd⟩ := hsp_all kind hk s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged
  have hrow := ch2A_exttbl_all sp hsp_lt; unfold ch2A_checkExtTblRow at hrow; dsimp only at hrow
  have h3' : ((sp % 2) == 1) = s.merged := h3
  have h2' : (((sp / 2) % 2) == 1) = s.prev.hasL := h2
  have h1' : ((((sp / 2) / 2) % 2) == 1) = s.prev.hasR := h1
  have h0' : (((((sp / 2) / 2) / 2) % 2) == 1) = s.prevPrev.hasR := h0
  have hkd' : ((((sp / 2) / 2) / 2) / 2) = kind := hkd
  rw [h3', h2', h1', h0', hkd'] at hrow
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte] at hrow; exact poolExtFrontierByVExt_sound hpout_ok ch2A_vext_all hcov hrow
  · subst h1; simp only [Nat.reduceBEq, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at hrow; exact poolExtFrontierByVExt_sound hpout_ok ch2A_vext_all hcov hrow
  · subst h2; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hrow; exact poolExtM1InByVExt_sound hpout_ok ch2A_vext_all hcov hrow

theorem ch2A_edge_sound {eid : Nat} (heid : eid < 4534)
    {pid_in cid em_in em_out pid_out : Nat} {is_first : Bool}
    (he : edgeSpec eid = some (pid_in, cid, em_in, em_out, is_first, pid_out))
    (hcid : ch2A_isCid cid = true) :
    let iid := ch2A_edgeIid.get eid
    iid < ch2A_Ninp ∧ ch2A_inpPin.get iid = pid_in ∧ ch2A_inpEm.get iid = em_in ∧
    ch2A_inpFirst.get iid = is_first ∧
    ∃ A : List DP13, poolGet pid_out = (.std A, true) ∧
      ∀ g ∈ ch2A_tgtNodes.get (cid - 269),
        let s := ch2A_gFS.get g
        g < ch2A_NG →
        (em_out = 0 → poolLeBool DP13.leBool A
          (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false false 0
            ((ch2A_table iid).poolAt g)) = true) ∧
        (em_out = 1 → poolLeBool DP13.leBool A
          (poolExtractRunToFrontier true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false true 0
            ((ch2A_table iid).poolAt g)) = true) ∧
        (em_out = 2 → poolLeBool DP13.leBool A
          (poolExtractRunToM1In true s.prevPrev.hasR s.prev.hasR s.prev.hasL s.merged false
            ((ch2A_table iid).poolAt g)) = true) := by
  have hc := ch2A_edge_all eid heid
  unfold ch2A_checkEdgeOne at hc; rw [he] at hc; dsimp only at hc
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
        have hne_p : ch2A_nodePool (ch2A_edgeIid.get eid) g ≠ 0 := fun h0 => by simp [h0] at h1
        simp only [hne_p, ↓reduceIte] at h1
        set kind : Nat := if em_out = 2 then 2 else if em_out = 1 then 1 else 0
        have hkind_le : kind ≤ 2 := by change (if em_out = 2 then 2 else if em_out = 1 then 1 else 0) ≤ 2; split_ifs <;> omega
        have hres := ch2A_extByVExt_sound hkind_le hpout_lt h1
        rw [hA] at hres
        rw [ch2A_table, mkFixTableV2_poolAt hg_lt]
        refine ⟨fun h0 => hres.1 (by simp [kind, h0]), fun h1' => hres.2.1 (by simp [kind, h1']), fun h2' => hres.2.2 (by simp [kind, h2'])⟩

theorem ch2A_tgt_complete {g : Nat} (hg : g < ch2A_NG) :
    ch2A_checkTgtOne g = true :=
  ch2A_tgt_all g hg

end Erdos1066.Lower19_72.CertRuleCh2A
