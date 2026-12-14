module

public import Erdos1066.Lower19_72_CertRule_S3_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleS3

open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleFastV2

set_option maxRecDepth 200000

theorem s3_meta_chk_2 : checkRangeFast (s3_checkMetaOne) 748 374 = true := Eq.refl true
theorem s3_meta_chk_6 : checkRangeFast (s3_checkMetaOne) 2244 374 = true := Eq.refl true
theorem s3_meta_chk_10 : checkRangeFast (s3_checkMetaOne) 3739 373 = true := Eq.refl true
theorem s3_tgt_chk_2 : checkRangeFast (s3_checkTgtOne) 1388 694 = true := Eq.refl true
theorem s3_tgt_chk_6 : checkRangeFast (s3_checkTgtOne) 4164 694 = true := Eq.refl true
theorem s3_outPool_chk_2 : checkRangeFast (s3_checkOutPoolOne) 473 236 = true := Eq.refl true
theorem s3_outPool_chk_6 : checkRangeFast (s3_checkOutPoolOne) 1417 236 = true := Eq.refl true
theorem s3_stbl_chk_2 : checkRangeFast (checkStepTblRow s3_stMap s3_rcps s3_stepTbl s3_Ns) 18 9 = true := Eq.refl true
theorem s3_stbl_chk_6 : checkRangeFast (checkStepTblRow s3_stMap s3_rcps s3_stepTbl s3_Ns) 53 8 = true := Eq.refl true
theorem s3_exttbl_chk_2 : checkRangeFast (s3_checkExtTblRow) 32 16 = true := Eq.refl true
theorem s3_exttbl_chk_6 : checkRangeFast (s3_checkExtTblRow) 96 16 = true := Eq.refl true
theorem s3_eo6tbl_chk_2 : checkRangeFast (s3_checkExtO6TblRow) 16 8 = true := Eq.refl true
theorem s3_m5tbl_chk_2 : checkRangeFast (s3_checkBrM5TblRow) 42 12 = true := Eq.refl true
theorem s3_m5tbl_chk_6 : checkRangeFast (s3_checkBrM5TblRow) 125 20 = true := Eq.refl true
theorem s3_m5tbl_chk_10 : checkRangeFast (s3_checkBrM5TblRow) 209 20 = true := Eq.refl true
theorem s3_m5tbl_chk_14 : checkRangeFast (s3_checkBrM5TblRow) 289 20 = true := Eq.refl true
theorem s3_m5tbl_chk_18 : checkRangeFast (s3_checkBrM5TblRow) 367 18 = true := Eq.refl true
theorem s3_m5tbl_chk_22 : checkRangeFast (s3_checkBrM5TblRow) 426 19 = true := Eq.refl true
theorem s3_m5tbl_chk_26 : checkRangeFast (s3_checkBrM5TblRow) 497 17 = true := Eq.refl true
theorem s3_m5tbl_chk_30 : checkRangeFast (s3_checkBrM5TblRow) 553 15 = true := Eq.refl true
theorem s3_m5tbl_chk_34 : checkRangeFast (s3_checkBrM5TblRow) 607 14 = true := Eq.refl true
theorem s3_phATbl_chk_2 : checkRangeFast (s3_checkPhATblRow) 20 10 = true := Eq.refl true
theorem s3_phATbl_chk_6 : checkRangeFast (s3_checkPhATblRow) 60 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_2 : checkRangeFast (s3_checkPhBRTblRow) 20 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_6 : checkRangeFast (s3_checkPhBRTblRow) 60 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_10 : checkRangeFast (s3_checkPhBRTblRow) 100 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_14 : checkRangeFast (s3_checkPhBRTblRow) 140 10 = true := Eq.refl true
theorem s3_vst_chk_2 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 92 53 = true := Eq.refl true
theorem s3_vst_chk_6 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 334 33 = true := Eq.refl true
theorem s3_vst_chk_10 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 482 32 = true := Eq.refl true
theorem s3_vst_chk_14 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 648 70 = true := Eq.refl true
theorem s3_vst_chk_18 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 881 58 = true := Eq.refl true
theorem s3_vst_chk_22 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1126 49 = true := Eq.refl true
theorem s3_vst_chk_26 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1449 85 = true := Eq.refl true
theorem s3_vst_chk_30 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1761 83 = true := Eq.refl true
theorem s3_vst_chk_34 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2055 84 = true := Eq.refl true
theorem s3_vst_chk_38 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2300 104 = true := Eq.refl true
theorem s3_vst_chk_42 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2697 112 = true := Eq.refl true
theorem s3_vst_chk_46 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3056 89 = true := Eq.refl true
theorem s3_vst_chk_50 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3379 86 = true := Eq.refl true
theorem s3_vst_chk_54 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3724 143 = true := Eq.refl true
theorem s3_vst_chk_58 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 4172 310 = true := Eq.refl true
theorem s3_vst_chk_62 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 4895 124 = true := Eq.refl true
theorem s3_vst_chk_66 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5349 137 = true := Eq.refl true
theorem s3_vst_chk_70 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5787 30 = true := Eq.refl true
theorem s3_vst_chk_74 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5915 38 = true := Eq.refl true
theorem s3_vst_chk_78 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6094 47 = true := Eq.refl true
theorem s3_vst_chk_82 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6278 27 = true := Eq.refl true
theorem s3_vst_chk_86 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6417 58 = true := Eq.refl true
theorem s3_vst_chk_90 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6651 59 = true := Eq.refl true
theorem s3_vst_chk_94 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6860 30 = true := Eq.refl true
theorem s3_vst_chk_98 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7011 70 = true := Eq.refl true
theorem s3_vst_chk_102 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7199 58 = true := Eq.refl true
theorem s3_vst_chk_106 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7477 66 = true := Eq.refl true
theorem s3_vst_chk_110 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7700 64 = true := Eq.refl true
theorem s3_vst_chk_114 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7925 49 = true := Eq.refl true
theorem s3_vst_chk_118 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8125 120 = true := Eq.refl true
theorem s3_vst_chk_122 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8433 87 = true := Eq.refl true
theorem s3_vst_chk_126 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8635 37 = true := Eq.refl true
theorem s3_vst_chk_130 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8765 53 = true := Eq.refl true
theorem s3_vst_chk_134 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9093 50 = true := Eq.refl true
theorem s3_vst_chk_138 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9247 62 = true := Eq.refl true
theorem s3_vst_chk_142 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9472 40 = true := Eq.refl true
theorem s3_vst_chk_146 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9685 61 = true := Eq.refl true
theorem s3_vst_chk_150 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9932 46 = true := Eq.refl true
theorem s3_vst_chk_154 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10162 84 = true := Eq.refl true
theorem s3_vst_chk_158 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10445 55 = true := Eq.refl true
theorem s3_vst_chk_162 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10704 71 = true := Eq.refl true
theorem s3_vst_chk_166 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11015 33 = true := Eq.refl true
theorem s3_vst_chk_170 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11293 66 = true := Eq.refl true
theorem s3_vst_chk_174 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11608 58 = true := Eq.refl true
theorem s3_vst_chk_178 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11859 74 = true := Eq.refl true
theorem s3_vst_chk_182 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12134 63 = true := Eq.refl true
theorem s3_vst_chk_186 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12329 82 = true := Eq.refl true
theorem s3_vst_chk_190 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12561 43 = true := Eq.refl true
theorem s3_vst_chk_194 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12795 64 = true := Eq.refl true
theorem s3_vst_chk_198 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13027 73 = true := Eq.refl true
theorem s3_vst_chk_202 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13394 63 = true := Eq.refl true
theorem s3_vst_chk_206 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13619 71 = true := Eq.refl true
theorem s3_vst_chk_210 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13955 98 = true := Eq.refl true
theorem s3_vst_chk_214 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 14339 96 = true := Eq.refl true
theorem s3_vst_chk_218 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 14766 91 = true := Eq.refl true
theorem s3_vst_chk_222 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 15144 114 = true := Eq.refl true
theorem s3_vst_chk_226 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 15573 68 = true := Eq.refl true
theorem s3_vst_chk_230 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 15962 296 = true := Eq.refl true
theorem s3_vst_chk_234 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 16680 96 = true := Eq.refl true
theorem s3_vst_chk_238 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 17061 86 = true := Eq.refl true
theorem s3_vst_chk_242 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 17435 104 = true := Eq.refl true
theorem s3_vst_chk_246 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 17842 131 = true := Eq.refl true
theorem s3_vst_chk_250 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 18529 110 = true := Eq.refl true
theorem s3_vst_chk_254 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19013 162 = true := Eq.refl true
theorem s3_vst_chk_258 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19425 100 = true := Eq.refl true
theorem s3_vst_chk_262 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19780 79 = true := Eq.refl true
theorem s3_vst_chk_266 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20130 93 = true := Eq.refl true
theorem s3_vst_chk_270 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20486 102 = true := Eq.refl true
theorem s3_vst_chk_274 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20812 60 = true := Eq.refl true
theorem s3_vst_chk_278 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 21100 89 = true := Eq.refl true
theorem s3_vst_chk_282 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 21471 78 = true := Eq.refl true
theorem s3_vst_chk_286 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 21917 124 = true := Eq.refl true
theorem s3_vst_chk_290 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 22406 113 = true := Eq.refl true
theorem s3_vst_chk_294 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 23055 168 = true := Eq.refl true
theorem s3_vst_chk_298 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 23551 92 = true := Eq.refl true
theorem s3_vst_chk_302 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 23892 79 = true := Eq.refl true
theorem s3_vst_chk_306 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24228 67 = true := Eq.refl true
theorem s3_vst_chk_310 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24554 106 = true := Eq.refl true
theorem s3_vst_chk_314 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24924 66 = true := Eq.refl true
theorem s3_vst_chk_318 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25142 53 = true := Eq.refl true
theorem s3_vst_chk_322 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25480 84 = true := Eq.refl true
theorem s3_vst_chk_326 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25777 72 = true := Eq.refl true
theorem s3_vst_chk_330 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26073 128 = true := Eq.refl true
theorem s3_vst_chk_334 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26477 103 = true := Eq.refl true
theorem s3_vst_chk_338 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26879 86 = true := Eq.refl true
theorem s3_vst_chk_342 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27193 47 = true := Eq.refl true
theorem s3_vst_chk_346 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27470 61 = true := Eq.refl true
theorem s3_vst_chk_350 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27723 86 = true := Eq.refl true
theorem s3_vst_chk_354 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28108 96 = true := Eq.refl true
theorem s3_vst_chk_358 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28503 42 = true := Eq.refl true
theorem s3_vst_chk_362 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28834 124 = true := Eq.refl true
theorem s3_vst_chk_366 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 29281 118 = true := Eq.refl true
theorem s3_vst_chk_370 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 29746 133 = true := Eq.refl true
theorem s3_vst_chk_374 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 30253 126 = true := Eq.refl true
theorem s3_vst_chk_378 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 30825 155 = true := Eq.refl true
theorem s3_vst_chk_382 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 31362 84 = true := Eq.refl true
theorem s3_vst_chk_386 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 31776 194 = true := Eq.refl true
theorem s3_vst_chk_390 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32467 123 = true := Eq.refl true
theorem s3_vst_chk_394 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32753 55 = true := Eq.refl true
theorem s3_vst_chk_398 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32978 69 = true := Eq.refl true
theorem s3_vst_chk_402 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33313 73 = true := Eq.refl true
theorem s3_vst_chk_406 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33609 108 = true := Eq.refl true
theorem s3_vst_chk_410 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33975 91 = true := Eq.refl true
theorem s3_vst_chk_414 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34280 107 = true := Eq.refl true
theorem s3_vst_chk_418 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34656 55 = true := Eq.refl true
theorem s3_vst_chk_422 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35052 126 = true := Eq.refl true
theorem s3_vst_chk_426 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35429 72 = true := Eq.refl true
theorem s3_vst_chk_430 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35767 98 = true := Eq.refl true
theorem s3_vst_chk_434 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 36161 70 = true := Eq.refl true
theorem s3_vst_chk_438 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 36534 127 = true := Eq.refl true
theorem s3_vst_chk_442 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37012 123 = true := Eq.refl true
theorem s3_vst_chk_446 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37422 81 = true := Eq.refl true
theorem s3_vst_chk_450 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37730 86 = true := Eq.refl true
theorem s3_vst_chk_454 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 38063 84 = true := Eq.refl true
theorem s3_vst_chk_458 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 38589 104 = true := Eq.refl true
theorem s3_vst_chk_462 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 38992 126 = true := Eq.refl true
theorem s3_vst_chk_466 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 39485 130 = true := Eq.refl true
theorem s3_vst_chk_470 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 39989 125 = true := Eq.refl true
theorem s3_vst_chk_474 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 40419 87 = true := Eq.refl true
theorem s3_vst_chk_478 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 41080 174 = true := Eq.refl true
theorem s3_vst_chk_482 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 41654 120 = true := Eq.refl true
theorem s3_vst_chk_486 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 42129 117 = true := Eq.refl true
theorem s3_vst_chk_490 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 42805 153 = true := Eq.refl true
theorem s3_vst_chk_494 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 43412 92 = true := Eq.refl true
theorem s3_vst_chk_498 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 43770 86 = true := Eq.refl true
theorem s3_vst_chk_502 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44151 65 = true := Eq.refl true
theorem s3_vst_chk_506 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44570 96 = true := Eq.refl true
theorem s3_vst_chk_510 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44973 151 = true := Eq.refl true
theorem s3_vst_chk_514 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 45437 77 = true := Eq.refl true
theorem s3_vst_chk_518 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 45792 85 = true := Eq.refl true
theorem s3_vst_chk_522 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 46223 100 = true := Eq.refl true
theorem s3_vst_chk_526 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 46674 140 = true := Eq.refl true
theorem s3_vst_chk_530 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 47222 149 = true := Eq.refl true
theorem s3_vst_chk_534 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 47745 100 = true := Eq.refl true
theorem s3_vst_chk_538 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 48366 121 = true := Eq.refl true
theorem s3_vst_chk_542 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 48936 83 = true := Eq.refl true
theorem s3_vst_chk_546 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49299 92 = true := Eq.refl true
theorem s3_vst_chk_550 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49693 84 = true := Eq.refl true
theorem s3_vst_chk_554 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 50101 123 = true := Eq.refl true
theorem s3_vst_chk_558 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 50474 84 = true := Eq.refl true
theorem s3_vst_chk_562 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 50861 124 = true := Eq.refl true
theorem s3_vst_chk_566 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 51355 120 = true := Eq.refl true
theorem s3_vst_chk_570 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 51873 185 = true := Eq.refl true
theorem s3_vst_chk_574 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 52492 127 = true := Eq.refl true
theorem s3_vst_chk_578 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 52962 132 = true := Eq.refl true
theorem s3_vst_chk_582 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 53355 134 = true := Eq.refl true
theorem s3_vst_chk_586 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 53786 100 = true := Eq.refl true
theorem s3_vst_chk_590 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54200 82 = true := Eq.refl true
theorem s3_vst_chk_594 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54514 158 = true := Eq.refl true
theorem s3_vst_chk_598 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54936 66 = true := Eq.refl true
theorem s3_vst_chk_602 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 55298 100 = true := Eq.refl true
theorem s3_vst_chk_606 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 55753 115 = true := Eq.refl true
theorem s3_vst_chk_610 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56205 99 = true := Eq.refl true
theorem s3_vst_chk_614 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56600 80 = true := Eq.refl true
theorem s3_vst_chk_618 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56921 76 = true := Eq.refl true
theorem s3_vst_chk_622 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 57283 93 = true := Eq.refl true
theorem s3_vst_chk_626 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 57732 110 = true := Eq.refl true
theorem s3_vst_chk_630 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 58135 84 = true := Eq.refl true
theorem s3_vst_chk_634 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 58555 135 = true := Eq.refl true
theorem s3_vst_chk_638 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 59036 126 = true := Eq.refl true
theorem s3_vst_chk_642 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 59524 114 = true := Eq.refl true
theorem s3_vst_chk_646 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 60047 102 = true := Eq.refl true
theorem s3_vst_chk_650 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 60781 200 = true := Eq.refl true
theorem s3_vst_chk_654 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 61319 106 = true := Eq.refl true
theorem s3_vst_chk_658 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 61803 303 = true := Eq.refl true
theorem s3_vst_chk_662 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 62529 94 = true := Eq.refl true
theorem s3_vst_chk_666 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 62909 105 = true := Eq.refl true
theorem s3_vst_chk_670 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63308 66 = true := Eq.refl true
theorem s3_vst_chk_674 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63691 82 = true := Eq.refl true
theorem s3_vst_chk_678 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 64114 98 = true := Eq.refl true
theorem s3_vst_chk_682 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 64546 102 = true := Eq.refl true
theorem s3_vst_chk_686 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 64916 94 = true := Eq.refl true
theorem s3_vst_chk_690 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 65289 163 = true := Eq.refl true
theorem s3_vst_chk_694 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 65791 143 = true := Eq.refl true
theorem s3_vst_chk_698 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 66302 137 = true := Eq.refl true
theorem s3_vst_chk_702 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 66825 148 = true := Eq.refl true
theorem s3_vst_chk_706 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 67392 134 = true := Eq.refl true
theorem s3_vst_chk_710 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 68060 173 = true := Eq.refl true
theorem s3_vst_chk_714 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 68609 138 = true := Eq.refl true
theorem s3_vst_chk_718 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 69288 126 = true := Eq.refl true
theorem s3_vst_chk_722 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 69866 103 = true := Eq.refl true
theorem s3_pe_chk_2 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 180 50 = true := Eq.refl true
theorem s3_pe_chk_6 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 478 58 = true := Eq.refl true
theorem s3_pe_chk_10 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 664 48 = true := Eq.refl true
theorem s3_pe_chk_14 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 866 98 = true := Eq.refl true
theorem s3_pe_chk_18 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1199 35 = true := Eq.refl true
theorem s3_pe_chk_22 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1367 71 = true := Eq.refl true
theorem s3_pe_chk_26 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1741 105 = true := Eq.refl true
theorem s3_pe_chk_30 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1958 55 = true := Eq.refl true
theorem s3_pe_chk_34 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2279 64 = true := Eq.refl true
theorem s3_pe_chk_38 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2506 65 = true := Eq.refl true
theorem s3_pe_chk_42 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2756 39 = true := Eq.refl true
theorem s3_pe_chk_46 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2894 36 = true := Eq.refl true
theorem s3_pe_chk_50 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3033 41 = true := Eq.refl true
theorem s3_pe_chk_54 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3197 62 = true := Eq.refl true
theorem s3_pe_chk_58 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3351 80 = true := Eq.refl true
theorem s3_pe_chk_62 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3516 38 = true := Eq.refl true
theorem s3_pe_chk_66 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3787 70 = true := Eq.refl true
theorem s3_pe_chk_70 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3925 46 = true := Eq.refl true
theorem s3_pe_chk_74 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4082 18 = true := Eq.refl true
theorem s3_pe_chk_78 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4252 54 = true := Eq.refl true
theorem s3_pe_chk_82 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4491 145 = true := Eq.refl true
theorem s3_pe_chk_86 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4881 89 = true := Eq.refl true
theorem s3_pe_chk_90 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5169 85 = true := Eq.refl true
theorem s3_pe_chk_94 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5460 29 = true := Eq.refl true
theorem s3_pe_chk_98 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5571 9 = true := Eq.refl true
theorem s3_pe_chk_102 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5656 94 = true := Eq.refl true
theorem s3_pe_chk_106 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5934 59 = true := Eq.refl true
theorem s3_pe_chk_110 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6214 22 = true := Eq.refl true
theorem s3_pe_chk_114 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6373 37 = true := Eq.refl true
theorem s3_pe_chk_118 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6597 39 = true := Eq.refl true
theorem s3_pe_chk_122 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6819 22 = true := Eq.refl true
theorem s3_pe_chk_126 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6950 39 = true := Eq.refl true
theorem s3_pe_chk_130 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7112 51 = true := Eq.refl true
theorem s3_pe_chk_134 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7488 107 = true := Eq.refl true
theorem s3_pe_chk_138 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7848 117 = true := Eq.refl true
theorem s3_pe_chk_142 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8046 36 = true := Eq.refl true
theorem s3_pe_chk_146 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8191 53 = true := Eq.refl true
theorem s3_pe_chk_150 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8433 32 = true := Eq.refl true
theorem s3_pe_chk_154 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8670 63 = true := Eq.refl true
theorem s3_pe_chk_158 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8941 50 = true := Eq.refl true
theorem s3_pe_chk_162 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9132 35 = true := Eq.refl true
theorem s3_pe_chk_166 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9286 37 = true := Eq.refl true
theorem s3_pe_chk_170 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9476 44 = true := Eq.refl true
theorem s3_pe_chk_174 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9721 15 = true := Eq.refl true
theorem s3_pe_chk_178 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9846 29 = true := Eq.refl true
theorem s3_pe_chk_182 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9952 85 = true := Eq.refl true
theorem s3_pe_chk_186 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10172 70 = true := Eq.refl true
theorem s3_pe_chk_190 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10378 65 = true := Eq.refl true
theorem s3_pe_chk_194 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10783 88 = true := Eq.refl true
theorem s3_pe_chk_198 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11135 52 = true := Eq.refl true
theorem s3_pe_chk_202 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11384 30 = true := Eq.refl true
theorem s3_pe_chk_206 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11490 24 = true := Eq.refl true
theorem s3_pe_chk_210 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11744 49 = true := Eq.refl true
theorem s3_pe_chk_214 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11966 62 = true := Eq.refl true
theorem s3_pe_chk_218 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12282 42 = true := Eq.refl true
theorem s3_pe_chk_222 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12440 58 = true := Eq.refl true
theorem s3_pe_chk_226 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12639 53 = true := Eq.refl true
theorem s3_pe_chk_230 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12899 49 = true := Eq.refl true
theorem s3_pe_chk_234 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13106 88 = true := Eq.refl true
theorem s3_pe_chk_238 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13349 49 = true := Eq.refl true
theorem s3_pe_chk_242 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13510 22 = true := Eq.refl true
theorem s3_pe_chk_246 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13726 75 = true := Eq.refl true
theorem s3_pe_chk_250 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14121 96 = true := Eq.refl true
theorem s3_pe_chk_254 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14457 92 = true := Eq.refl true
theorem s3_pe_chk_258 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14784 30 = true := Eq.refl true
theorem s3_pe_chk_262 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14908 28 = true := Eq.refl true
theorem s3_pe_chk_266 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15127 147 = true := Eq.refl true
theorem s3_pe_chk_270 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15517 115 = true := Eq.refl true
theorem s3_pe_chk_274 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15762 43 = true := Eq.refl true
theorem s3_pe_chk_278 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15933 74 = true := Eq.refl true
theorem s3_pe_chk_282 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16153 90 = true := Eq.refl true
theorem s3_pe_chk_286 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16431 47 = true := Eq.refl true
theorem s3_pe_chk_290 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16582 90 = true := Eq.refl true
theorem s3_pe_chk_294 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16848 63 = true := Eq.refl true
theorem s3_pe_chk_298 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17233 104 = true := Eq.refl true
theorem s3_pe_chk_302 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17571 85 = true := Eq.refl true
theorem s3_pe_chk_306 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17795 36 = true := Eq.refl true
theorem s3_pe_chk_310 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18040 68 = true := Eq.refl true
theorem s3_pe_chk_314 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18306 39 = true := Eq.refl true
theorem s3_pe_chk_318 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18468 38 = true := Eq.refl true
theorem s3_pe_chk_322 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18660 117 = true := Eq.refl true
theorem s3_pe_chk_326 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18912 38 = true := Eq.refl true
theorem s3_pe_chk_330 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19100 57 = true := Eq.refl true
theorem s3_pe_chk_334 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19442 85 = true := Eq.refl true
theorem s3_pe_chk_338 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19751 114 = true := Eq.refl true
theorem s3_pe_chk_342 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20046 39 = true := Eq.refl true
theorem s3_pe_chk_346 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20269 51 = true := Eq.refl true
theorem s3_pe_chk_350 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20591 121 = true := Eq.refl true
theorem s3_pe_chk_354 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20855 38 = true := Eq.refl true
theorem s3_pe_chk_358 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21103 10 = true := Eq.refl true
theorem s3_pe_chk_362 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21211 37 = true := Eq.refl true
theorem s3_pe_chk_366 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21323 32 = true := Eq.refl true
theorem s3_pe_chk_370 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21469 56 = true := Eq.refl true
theorem s3_pe_chk_374 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21607 40 = true := Eq.refl true
theorem s3_pe_chk_378 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21892 20 = true := Eq.refl true
theorem s3_pe_chk_382 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21977 22 = true := Eq.refl true
theorem s3_pe_chk_386 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22079 28 = true := Eq.refl true
theorem s3_pe_chk_390 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22167 67 = true := Eq.refl true
theorem s3_pe_chk_394 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22355 50 = true := Eq.refl true
theorem s3_pe_chk_398 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22551 95 = true := Eq.refl true
theorem s3_pe_chk_402 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22867 52 = true := Eq.refl true
theorem s3_pe_chk_406 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23124 40 = true := Eq.refl true
theorem s3_pe_chk_410 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23324 41 = true := Eq.refl true
theorem s3_pe_chk_414 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23535 19 = true := Eq.refl true
theorem s3_pe_chk_418 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23598 18 = true := Eq.refl true
theorem s3_pe_chk_422 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23655 18 = true := Eq.refl true
theorem s3_pe_chk_426 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23755 124 = true := Eq.refl true
theorem s3_pe_chk_430 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24062 89 = true := Eq.refl true
theorem s3_pe_chk_434 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24328 44 = true := Eq.refl true
theorem s3_pe_chk_438 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24503 36 = true := Eq.refl true
theorem s3_pe_chk_442 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24679 45 = true := Eq.refl true
theorem s3_pe_chk_446 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24881 123 = true := Eq.refl true
theorem s3_pe_chk_450 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25124 37 = true := Eq.refl true
theorem s3_pe_chk_454 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25256 23 = true := Eq.refl true
theorem s3_pe_chk_458 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25427 53 = true := Eq.refl true
theorem s3_pe_chk_462 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25639 65 = true := Eq.refl true
theorem s3_pe_chk_466 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26011 94 = true := Eq.refl true
theorem s3_pe_chk_470 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26333 93 = true := Eq.refl true
theorem s3_pe_chk_474 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26636 16 = true := Eq.refl true
theorem s3_pe_chk_478 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26731 26 = true := Eq.refl true
theorem s3_pe_chk_482 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26821 69 = true := Eq.refl true
theorem s3_pe_chk_486 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 27065 69 = true := Eq.refl true
theorem s3_node_chk_2 : checkRangeFast (s3_checkNodeAll) 807 395 = true := Eq.refl true
theorem s3_node_chk_6 : checkRangeFast (s3_checkNodeAll) 2302 373 = true := Eq.refl true
theorem s3_node_chk_10 : checkRangeFast (s3_checkNodeAll) 3909 429 = true := Eq.refl true
theorem s3_node_chk_14 : checkRangeFast (s3_checkNodeAll) 5586 392 = true := Eq.refl true
theorem s3_node_chk_18 : checkRangeFast (s3_checkNodeAll) 7095 357 = true := Eq.refl true
theorem s3_node_chk_22 : checkRangeFast (s3_checkNodeAll) 8679 430 = true := Eq.refl true
theorem s3_node_chk_26 : checkRangeFast (s3_checkNodeAll) 10364 394 = true := Eq.refl true
theorem s3_node_chk_30 : checkRangeFast (s3_checkNodeAll) 11886 317 = true := Eq.refl true
theorem s3_node_chk_34 : checkRangeFast (s3_checkNodeAll) 13451 426 = true := Eq.refl true
theorem s3_node_chk_38 : checkRangeFast (s3_checkNodeAll) 15129 400 = true := Eq.refl true
theorem s3_node_chk_42 : checkRangeFast (s3_checkNodeAll) 16663 329 = true := Eq.refl true
theorem s3_node_chk_46 : checkRangeFast (s3_checkNodeAll) 18218 427 = true := Eq.refl true
theorem s3_node_chk_50 : checkRangeFast (s3_checkNodeAll) 19899 405 = true := Eq.refl true
theorem s3_node_chk_54 : checkRangeFast (s3_checkNodeAll) 21452 333 = true := Eq.refl true
theorem s3_node_chk_58 : checkRangeFast (s3_checkNodeAll) 22983 432 = true := Eq.refl true
theorem s3_node_chk_62 : checkRangeFast (s3_checkNodeAll) 24670 412 = true := Eq.refl true
theorem s3_node_chk_66 : checkRangeFast (s3_checkNodeAll) 26241 339 = true := Eq.refl true
theorem s3_node_chk_70 : checkRangeFast (s3_checkNodeAll) 27754 425 = true := Eq.refl true
theorem s3_node_chk_74 : checkRangeFast (s3_checkNodeAll) 29436 420 = true := Eq.refl true
theorem s3_node_chk_78 : checkRangeFast (s3_checkNodeAll) 31025 343 = true := Eq.refl true
theorem s3_node_chk_82 : checkRangeFast (s3_checkNodeAll) 32516 433 = true := Eq.refl true
theorem s3_node_chk_86 : checkRangeFast (s3_checkNodeAll) 34209 422 = true := Eq.refl true
theorem s3_node_chk_90 : checkRangeFast (s3_checkNodeAll) 35817 337 = true := Eq.refl true
theorem s3_node_chk_94 : checkRangeFast (s3_checkNodeAll) 37286 433 = true := Eq.refl true
theorem s3_node_chk_98 : checkRangeFast (s3_checkNodeAll) 38988 410 = true := Eq.refl true
theorem s3_node_chk_102 : checkRangeFast (s3_checkNodeAll) 40592 345 = true := Eq.refl true
theorem s3_node_chk_106 : checkRangeFast (s3_checkNodeAll) 42051 425 = true := Eq.refl true
theorem s3_node_chk_110 : checkRangeFast (s3_checkNodeAll) 43764 398 = true := Eq.refl true
theorem s3_node_chk_114 : checkRangeFast (s3_checkNodeAll) 45363 356 = true := Eq.refl true
theorem s3_node_chk_118 : checkRangeFast (s3_checkNodeAll) 46821 425 = true := Eq.refl true
theorem s3_node_chk_122 : checkRangeFast (s3_checkNodeAll) 48532 392 = true := Eq.refl true
theorem s3_node_chk_126 : checkRangeFast (s3_checkNodeAll) 50132 373 = true := Eq.refl true
theorem s3_node_chk_130 : checkRangeFast (s3_checkNodeAll) 51595 408 = true := Eq.refl true
theorem s3_node_chk_134 : checkRangeFast (s3_checkNodeAll) 53293 401 = true := Eq.refl true
theorem s3_node_chk_138 : checkRangeFast (s3_checkNodeAll) 54906 383 = true := Eq.refl true
theorem s3_node_chk_142 : checkRangeFast (s3_checkNodeAll) 56378 391 = true := Eq.refl true
theorem s3_node_chk_146 : checkRangeFast (s3_checkNodeAll) 58055 407 = true := Eq.refl true
theorem s3_node_chk_150 : checkRangeFast (s3_checkNodeAll) 59670 402 = true := Eq.refl true
theorem s3_node_chk_154 : checkRangeFast (s3_checkNodeAll) 61138 394 = true := Eq.refl true
theorem s3_node_chk_158 : checkRangeFast (s3_checkNodeAll) 62817 419 = true := Eq.refl true
theorem s3_node_chk_162 : checkRangeFast (s3_checkNodeAll) 64437 403 = true := Eq.refl true
theorem s3_node_chk_166 : checkRangeFast (s3_checkNodeAll) 65904 388 = true := Eq.refl true
theorem s3_node_chk_170 : checkRangeFast (s3_checkNodeAll) 67575 429 = true := Eq.refl true
theorem s3_node_chk_174 : checkRangeFast (s3_checkNodeAll) 69204 398 = true := Eq.refl true
theorem s3_node_chk_178 : checkRangeFast (s3_checkNodeAll) 70676 382 = true := Eq.refl true
theorem s3_node_chk_182 : checkRangeFast (s3_checkNodeAll) 72333 430 = true := Eq.refl true
theorem s3_node_chk_186 : checkRangeFast (s3_checkNodeAll) 73969 399 = true := Eq.refl true
theorem s3_node_chk_190 : checkRangeFast (s3_checkNodeAll) 75440 403 = true := Eq.refl true
theorem s3_node_chk_194 : checkRangeFast (s3_checkNodeAll) 77094 427 = true := Eq.refl true
theorem s3_node_chk_198 : checkRangeFast (s3_checkNodeAll) 78739 393 = true := Eq.refl true
theorem s3_node_chk_202 : checkRangeFast (s3_checkNodeAll) 80183 422 = true := Eq.refl true
theorem s3_node_chk_206 : checkRangeFast (s3_checkNodeAll) 81847 426 = true := Eq.refl true
theorem s3_node_chk_210 : checkRangeFast (s3_checkNodeAll) 83500 390 = true := Eq.refl true
theorem s3_node_chk_214 : checkRangeFast (s3_checkNodeAll) 84966 387 = true := Eq.refl true
theorem s3_node_chk_218 : checkRangeFast (s3_checkNodeAll) 86593 424 = true := Eq.refl true
theorem s3_vext_chk_2 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 1843 982 = true := Eq.refl true
theorem s3_vext_chk_6 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 5734 633 = true := Eq.refl true
theorem s3_vext_chk_10 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 8125 909 = true := Eq.refl true
theorem s3_vext_chk_14 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 11764 704 = true := Eq.refl true
theorem s3_vext_chk_18 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 14524 890 = true := Eq.refl true
theorem s3_vext_chk_22 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 18405 921 = true := Eq.refl true
theorem s3_vext_chk_26 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 21866 898 = true := Eq.refl true
theorem s3_vext_chk_30 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 24846 918 = true := Eq.refl true
theorem s3_vext_chk_34 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 28552 568 = true := Eq.refl true
theorem s3_vext_chk_38 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 31399 997 = true := Eq.refl true
theorem s3_vext_chk_42 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 34677 980 = true := Eq.refl true
theorem s3_vext_chk_46 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 38464 662 = true := Eq.refl true
theorem s3_vext_chk_50 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 41901 997 = true := Eq.refl true
theorem s3_vext_chk_54 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 45572 922 = true := Eq.refl true
theorem s3_vext_chk_58 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 48890 762 = true := Eq.refl true
theorem s3_vext_chk_62 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 51911 993 = true := Eq.refl true
theorem s3_vext_chk_66 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 55391 989 = true := Eq.refl true
theorem s3_vext_chk_70 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 58842 797 = true := Eq.refl true
theorem s3_vext_chk_74 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 62473 984 = true := Eq.refl true
theorem s3_vext_chk_78 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 66378 927 = true := Eq.refl true
theorem s3_eo6_chk_2 : checkRangeFast (s3_checkExtO6At) 174 34 = true := Eq.refl true
theorem s3_eo6_chk_6 : checkRangeFast (s3_checkExtO6At) 419 33 = true := Eq.refl true
theorem s3_eo6_chk_10 : checkRangeFast (s3_checkExtO6At) 634 57 = true := Eq.refl true
theorem s3_eo6_chk_14 : checkRangeFast (s3_checkExtO6At) 817 34 = true := Eq.refl true
theorem s3_eo6_chk_18 : checkRangeFast (s3_checkExtO6At) 1013 75 = true := Eq.refl true
theorem s3_eo6_chk_22 : checkRangeFast (s3_checkExtO6At) 1257 57 = true := Eq.refl true
theorem s3_eo6_chk_26 : checkRangeFast (s3_checkExtO6At) 1443 45 = true := Eq.refl true
theorem s3_eo6_chk_30 : checkRangeFast (s3_checkExtO6At) 1613 54 = true := Eq.refl true
theorem s3_eo6_chk_34 : checkRangeFast (s3_checkExtO6At) 1801 41 = true := Eq.refl true
theorem s3_eo6_chk_38 : checkRangeFast (s3_checkExtO6At) 1941 28 = true := Eq.refl true
theorem s3_eo6_chk_42 : checkRangeFast (s3_checkExtO6At) 2072 50 = true := Eq.refl true
theorem s3_eo6_chk_46 : checkRangeFast (s3_checkExtO6At) 2205 34 = true := Eq.refl true
theorem s3_eo6_chk_50 : checkRangeFast (s3_checkExtO6At) 2335 18 = true := Eq.refl true
theorem s3_eo6_chk_54 : checkRangeFast (s3_checkExtO6At) 2423 22 = true := Eq.refl true
theorem s3_eo6_chk_58 : checkRangeFast (s3_checkExtO6At) 2557 19 = true := Eq.refl true
theorem s3_eo6_chk_62 : checkRangeFast (s3_checkExtO6At) 2704 17 = true := Eq.refl true
theorem s3_eo6_chk_66 : checkRangeFast (s3_checkExtO6At) 2838 31 = true := Eq.refl true
theorem s3_eo6_chk_70 : checkRangeFast (s3_checkExtO6At) 2948 19 = true := Eq.refl true
theorem s3_eo6_chk_74 : checkRangeFast (s3_checkExtO6At) 3056 37 = true := Eq.refl true
theorem s3_eo6_chk_78 : checkRangeFast (s3_checkExtO6At) 3173 17 = true := Eq.refl true
theorem s3_eo6_chk_82 : checkRangeFast (s3_checkExtO6At) 3272 18 = true := Eq.refl true
theorem s3_eo6_chk_86 : checkRangeFast (s3_checkExtO6At) 3363 37 = true := Eq.refl true
theorem s3_eo6_chk_90 : checkRangeFast (s3_checkExtO6At) 3505 41 = true := Eq.refl true
theorem s3_eo6_chk_94 : checkRangeFast (s3_checkExtO6At) 3635 26 = true := Eq.refl true
theorem s3_eo6_chk_98 : checkRangeFast (s3_checkExtO6At) 3750 35 = true := Eq.refl true
theorem s3_eo6_chk_102 : checkRangeFast (s3_checkExtO6At) 3884 25 = true := Eq.refl true
theorem s3_eo6_chk_106 : checkRangeFast (s3_checkExtO6At) 3970 30 = true := Eq.refl true
theorem s3_m5_chk_2 : checkRangeFast (s3_checkMid5At) 79 28 = true := Eq.refl true
theorem s3_m5_chk_6 : checkRangeFast (s3_checkMid5At) 221 24 = true := Eq.refl true
theorem s3_m5_chk_10 : checkRangeFast (s3_checkMid5At) 355 31 = true := Eq.refl true
theorem s3_m5_chk_14 : checkRangeFast (s3_checkMid5At) 492 37 = true := Eq.refl true
theorem s3_m5_chk_18 : checkRangeFast (s3_checkMid5At) 635 39 = true := Eq.refl true
theorem s3_m5_chk_22 : checkRangeFast (s3_checkMid5At) 773 33 = true := Eq.refl true
theorem s3_m5_chk_26 : checkRangeFast (s3_checkMid5At) 911 40 = true := Eq.refl true
theorem s3_m5_chk_30 : checkRangeFast (s3_checkMid5At) 1058 28 = true := Eq.refl true
theorem s3_m5_chk_34 : checkRangeFast (s3_checkMid5At) 1190 37 = true := Eq.refl true
theorem s3_m5_chk_38 : checkRangeFast (s3_checkMid5At) 1335 26 = true := Eq.refl true
theorem s3_m5_chk_42 : checkRangeFast (s3_checkMid5At) 1396 8 = true := Eq.refl true
theorem s3_m5_chk_46 : checkRangeFast (s3_checkMid5At) 1436 11 = true := Eq.refl true
theorem s3_m5_chk_50 : checkRangeFast (s3_checkMid5At) 1465 12 = true := Eq.refl true
theorem s3_m5_chk_54 : checkRangeFast (s3_checkMid5At) 1506 10 = true := Eq.refl true
theorem s3_m5_chk_58 : checkRangeFast (s3_checkMid5At) 1543 11 = true := Eq.refl true
theorem s3_m5_chk_62 : checkRangeFast (s3_checkMid5At) 1583 11 = true := Eq.refl true
theorem s3_m5_chk_66 : checkRangeFast (s3_checkMid5At) 1616 8 = true := Eq.refl true
theorem s3_m5_chk_70 : checkRangeFast (s3_checkMid5At) 1655 10 = true := Eq.refl true
theorem s3_m5_chk_74 : checkRangeFast (s3_checkMid5At) 1690 11 = true := Eq.refl true
theorem s3_m5_chk_78 : checkRangeFast (s3_checkMid5At) 1730 10 = true := Eq.refl true
theorem s3_m5_chk_82 : checkRangeFast (s3_checkMid5At) 1773 4 = true := Eq.refl true
theorem s3_m5_chk_86 : checkRangeFast (s3_checkMid5At) 1803 10 = true := Eq.refl true
theorem s3_m5_chk_90 : checkRangeFast (s3_checkMid5At) 1842 6 = true := Eq.refl true
theorem s3_m5_chk_94 : checkRangeFast (s3_checkMid5At) 1880 10 = true := Eq.refl true
theorem s3_m5_chk_98 : checkRangeFast (s3_checkMid5At) 1920 11 = true := Eq.refl true
theorem s3_m5_chk_102 : checkRangeFast (s3_checkMid5At) 1950 9 = true := Eq.refl true
theorem s3_m5_chk_106 : checkRangeFast (s3_checkMid5At) 1991 11 = true := Eq.refl true
theorem s3_m5_chk_110 : checkRangeFast (s3_checkMid5At) 2027 11 = true := Eq.refl true
theorem s3_m5_chk_114 : checkRangeFast (s3_checkMid5At) 2066 11 = true := Eq.refl true
theorem s3_m5_chk_118 : checkRangeFast (s3_checkMid5At) 2103 7 = true := Eq.refl true
theorem s3_m5_chk_122 : checkRangeFast (s3_checkMid5At) 2139 8 = true := Eq.refl true
theorem s3_m5_chk_126 : checkRangeFast (s3_checkMid5At) 2174 12 = true := Eq.refl true
theorem s3_m5_chk_130 : checkRangeFast (s3_checkMid5At) 2215 7 = true := Eq.refl true
theorem s3_m5_chk_134 : checkRangeFast (s3_checkMid5At) 2253 9 = true := Eq.refl true
theorem s3_m5_chk_138 : checkRangeFast (s3_checkMid5At) 2280 12 = true := Eq.refl true
theorem s3_m5_chk_142 : checkRangeFast (s3_checkMid5At) 2320 11 = true := Eq.refl true
theorem s3_m5_chk_146 : checkRangeFast (s3_checkMid5At) 2357 11 = true := Eq.refl true
theorem s3_m5_chk_150 : checkRangeFast (s3_checkMid5At) 2395 10 = true := Eq.refl true
theorem s3_m5_chk_154 : checkRangeFast (s3_checkMid5At) 2429 7 = true := Eq.refl true
theorem s3_m5_chk_158 : checkRangeFast (s3_checkMid5At) 2465 8 = true := Eq.refl true
theorem s3_m5_chk_162 : checkRangeFast (s3_checkMid5At) 2497 9 = true := Eq.refl true
theorem s3_m5_chk_166 : checkRangeFast (s3_checkMid5At) 2536 8 = true := Eq.refl true
theorem s3_m5_chk_170 : checkRangeFast (s3_checkMid5At) 2575 11 = true := Eq.refl true
theorem s3_m5_chk_174 : checkRangeFast (s3_checkMid5At) 2603 9 = true := Eq.refl true
theorem s3_m5_chk_178 : checkRangeFast (s3_checkMid5At) 2643 10 = true := Eq.refl true
theorem s3_m5_chk_182 : checkRangeFast (s3_checkMid5At) 2678 10 = true := Eq.refl true
theorem s3_m5_chk_186 : checkRangeFast (s3_checkMid5At) 2715 11 = true := Eq.refl true
theorem s3_m5_chk_190 : checkRangeFast (s3_checkMid5At) 2753 4 = true := Eq.refl true
theorem s3_m5_chk_194 : checkRangeFast (s3_checkMid5At) 2785 10 = true := Eq.refl true
theorem s3_m5_chk_198 : checkRangeFast (s3_checkMid5At) 2822 11 = true := Eq.refl true
theorem s3_m5_chk_202 : checkRangeFast (s3_checkMid5At) 2859 4 = true := Eq.refl true
theorem s3_m5_chk_206 : checkRangeFast (s3_checkMid5At) 2891 10 = true := Eq.refl true
theorem s3_m5_chk_210 : checkRangeFast (s3_checkMid5At) 2927 11 = true := Eq.refl true
theorem s3_m5_chk_214 : checkRangeFast (s3_checkMid5At) 2965 4 = true := Eq.refl true
theorem s3_m5_chk_218 : checkRangeFast (s3_checkMid5At) 2997 10 = true := Eq.refl true
theorem s3_m5_chk_222 : checkRangeFast (s3_checkMid5At) 3033 11 = true := Eq.refl true
theorem s3_m5_chk_226 : checkRangeFast (s3_checkMid5At) 3071 4 = true := Eq.refl true
theorem s3_m5_chk_230 : checkRangeFast (s3_checkMid5At) 3103 10 = true := Eq.refl true
theorem s3_m5_chk_234 : checkRangeFast (s3_checkMid5At) 3139 11 = true := Eq.refl true
theorem s3_m5_chk_238 : checkRangeFast (s3_checkMid5At) 3177 4 = true := Eq.refl true
theorem s3_m5_chk_242 : checkRangeFast (s3_checkMid5At) 3209 10 = true := Eq.refl true
theorem s3_m5_chk_246 : checkRangeFast (s3_checkMid5At) 3245 10 = true := Eq.refl true
theorem s3_m5_chk_250 : checkRangeFast (s3_checkMid5At) 3282 3 = true := Eq.refl true
theorem s3_m5_chk_254 : checkRangeFast (s3_checkMid5At) 3312 8 = true := Eq.refl true
theorem s3_m5_chk_258 : checkRangeFast (s3_checkMid5At) 3346 9 = true := Eq.refl true
theorem s3_m5_chk_262 : checkRangeFast (s3_checkMid5At) 3386 4 = true := Eq.refl true
theorem s3_m5_chk_266 : checkRangeFast (s3_checkMid5At) 3413 9 = true := Eq.refl true
theorem s3_m5_chk_270 : checkRangeFast (s3_checkMid5At) 3449 9 = true := Eq.refl true
theorem s3_m5_chk_274 : checkRangeFast (s3_checkMid5At) 3489 6 = true := Eq.refl true
theorem s3_m5_chk_278 : checkRangeFast (s3_checkMid5At) 3516 11 = true := Eq.refl true
theorem s3_m5_chk_282 : checkRangeFast (s3_checkMid5At) 3554 9 = true := Eq.refl true
theorem s3_m5_chk_286 : checkRangeFast (s3_checkMid5At) 3593 7 = true := Eq.refl true
theorem s3_m5_chk_290 : checkRangeFast (s3_checkMid5At) 3619 11 = true := Eq.refl true
theorem s3_m5_chk_294 : checkRangeFast (s3_checkMid5At) 3658 6 = true := Eq.refl true
theorem s3_m5_chk_298 : checkRangeFast (s3_checkMid5At) 3693 10 = true := Eq.refl true
theorem s3_m5_chk_302 : checkRangeFast (s3_checkMid5At) 3718 8 = true := Eq.refl true
theorem s3_m5_chk_306 : checkRangeFast (s3_checkMid5At) 3756 9 = true := Eq.refl true
theorem s3_m5_chk_310 : checkRangeFast (s3_checkMid5At) 3791 10 = true := Eq.refl true
theorem s3_m5_chk_314 : checkRangeFast (s3_checkMid5At) 3820 6 = true := Eq.refl true
theorem s3_m5_chk_318 : checkRangeFast (s3_checkMid5At) 3856 10 = true := Eq.refl true
theorem s3_m5_chk_322 : checkRangeFast (s3_checkMid5At) 3893 10 = true := Eq.refl true
theorem s3_m5_chk_326 : checkRangeFast (s3_checkMid5At) 3922 8 = true := Eq.refl true
theorem s3_m5_chk_330 : checkRangeFast (s3_checkMid5At) 3957 9 = true := Eq.refl true
theorem s3_m5_chk_334 : checkRangeFast (s3_checkMid5At) 3990 10 = true := Eq.refl true
theorem s3_m5_chk_338 : checkRangeFast (s3_checkMid5At) 4025 3 = true := Eq.refl true
theorem s3_m5_chk_342 : checkRangeFast (s3_checkMid5At) 4055 8 = true := Eq.refl true
theorem s3_m5_chk_346 : checkRangeFast (s3_checkMid5At) 4087 9 = true := Eq.refl true
theorem s3_m5_chk_350 : checkRangeFast (s3_checkMid5At) 4126 5 = true := Eq.refl true
theorem s3_m5_chk_354 : checkRangeFast (s3_checkMid5At) 4150 11 = true := Eq.refl true
theorem s3_m5_chk_358 : checkRangeFast (s3_checkMid5At) 4187 5 = true := Eq.refl true
theorem s3_m5_chk_362 : checkRangeFast (s3_checkMid5At) 4219 9 = true := Eq.refl true
theorem s3_m5_chk_366 : checkRangeFast (s3_checkMid5At) 4243 6 = true := Eq.refl true
theorem s3_m5_chk_370 : checkRangeFast (s3_checkMid5At) 4274 9 = true := Eq.refl true
theorem s3_m5_chk_374 : checkRangeFast (s3_checkMid5At) 4306 10 = true := Eq.refl true
theorem s3_m5_chk_378 : checkRangeFast (s3_checkMid5At) 4341 3 = true := Eq.refl true
theorem s3_m5_chk_382 : checkRangeFast (s3_checkMid5At) 4361 10 = true := Eq.refl true
theorem s3_m5_chk_386 : checkRangeFast (s3_checkMid5At) 4395 7 = true := Eq.refl true
theorem s3_m5_chk_390 : checkRangeFast (s3_checkMid5At) 4425 9 = true := Eq.refl true
theorem s3_m5_chk_394 : checkRangeFast (s3_checkMid5At) 4450 3 = true := Eq.refl true
theorem s3_phA_chk_2 : checkRangeFast (s3_checkPhAAt) 46 26 = true := Eq.refl true
theorem s3_phA_chk_6 : checkRangeFast (s3_checkPhAAt) 144 26 = true := Eq.refl true
theorem s3_phA_chk_10 : checkRangeFast (s3_checkPhAAt) 210 7 = true := Eq.refl true
theorem s3_phA_chk_14 : checkRangeFast (s3_checkPhAAt) 238 4 = true := Eq.refl true
theorem s3_phA_chk_18 : checkRangeFast (s3_checkPhAAt) 261 8 = true := Eq.refl true
theorem s3_phA_chk_22 : checkRangeFast (s3_checkPhAAt) 288 7 = true := Eq.refl true
theorem s3_phA_chk_26 : checkRangeFast (s3_checkPhAAt) 310 7 = true := Eq.refl true
theorem s3_phA_chk_30 : checkRangeFast (s3_checkPhAAt) 337 7 = true := Eq.refl true
theorem s3_phA_chk_34 : checkRangeFast (s3_checkPhAAt) 359 7 = true := Eq.refl true
theorem s3_phA_chk_38 : checkRangeFast (s3_checkPhAAt) 385 6 = true := Eq.refl true
theorem s3_phA_chk_42 : checkRangeFast (s3_checkPhAAt) 410 5 = true := Eq.refl true
theorem s3_phA_chk_46 : checkRangeFast (s3_checkPhAAt) 435 6 = true := Eq.refl true
theorem s3_phA_chk_50 : checkRangeFast (s3_checkPhAAt) 461 5 = true := Eq.refl true
theorem s3_phA_chk_54 : checkRangeFast (s3_checkPhAAt) 484 7 = true := Eq.refl true
theorem s3_phA_chk_58 : checkRangeFast (s3_checkPhAAt) 509 6 = true := Eq.refl true
theorem s3_phA_chk_62 : checkRangeFast (s3_checkPhAAt) 528 7 = true := Eq.refl true
theorem s3_phA_chk_66 : checkRangeFast (s3_checkPhAAt) 552 5 = true := Eq.refl true
theorem s3_phA_chk_70 : checkRangeFast (s3_checkPhAAt) 575 3 = true := Eq.refl true
theorem s3_phA_chk_74 : checkRangeFast (s3_checkPhAAt) 593 5 = true := Eq.refl true
theorem s3_phA_chk_78 : checkRangeFast (s3_checkPhAAt) 614 6 = true := Eq.refl true
theorem s3_phA_chk_82 : checkRangeFast (s3_checkPhAAt) 634 3 = true := Eq.refl true
theorem s3_phBR_chk_2 : checkRangeFast (s3_checkPhBRAt) 74 28 = true := Eq.refl true
theorem s3_phBR_chk_6 : checkRangeFast (s3_checkPhBRAt) 209 27 = true := Eq.refl true
theorem s3_phBR_chk_10 : checkRangeFast (s3_checkPhBRAt) 343 25 = true := Eq.refl true
theorem s3_phBR_chk_14 : checkRangeFast (s3_checkPhBRAt) 478 23 = true := Eq.refl true
theorem s3_phBR_chk_18 : checkRangeFast (s3_checkPhBRAt) 612 25 = true := Eq.refl true
theorem s3_phBR_chk_22 : checkRangeFast (s3_checkPhBRAt) 738 35 = true := Eq.refl true
theorem s3_phBR_chk_26 : checkRangeFast (s3_checkPhBRAt) 873 24 = true := Eq.refl true
theorem s3_phBR_chk_30 : checkRangeFast (s3_checkPhBRAt) 994 33 = true := Eq.refl true
theorem s3_phBR_chk_34 : checkRangeFast (s3_checkPhBRAt) 1126 23 = true := Eq.refl true
theorem s3_phBR0_chk_2 : checkRangeFast (s3_checkPhBR0At) 24 12 = true := Eq.refl true
theorem s3_initRun_chk_2 : checkRangeFast (s3_checkInitRunOne) 4 2 = true := Eq.refl true
theorem s3_initRun_chk_6 : checkRangeFast (s3_checkInitRunOne) 12 2 = true := Eq.refl true
theorem s3_initCor_chk_2 : checkRangeFast (s3_checkInitCornerOne) 2 1 = true := Eq.refl true
theorem s3_initCor_chk_6 : checkRangeFast (s3_checkInitCornerOne) 6 1 = true := Eq.refl true
theorem s3_initCor_chk_10 : checkRangeFast (s3_checkInitCornerOne) 10 1 = true := Eq.refl true
theorem s3_initCor_chk_14 : checkRangeFast (s3_checkInitCornerOne) 14 1 = true := Eq.refl true
theorem s3_edge_chk_2 : checkRangeFast (s3_checkEdgeOne) 198 38 = true := Eq.refl true
theorem s3_edge_chk_6 : checkRangeFast (s3_checkEdgeOne) 461 75 = true := Eq.refl true
theorem s3_edge_chk_10 : checkRangeFast (s3_checkEdgeOne) 796 99 = true := Eq.refl true
theorem s3_edge_chk_14 : checkRangeFast (s3_checkEdgeOne) 1083 98 = true := Eq.refl true
theorem s3_edge_chk_18 : checkRangeFast (s3_checkEdgeOne) 1379 98 = true := Eq.refl true
theorem s3_edge_chk_22 : checkRangeFast (s3_checkEdgeOne) 1719 97 = true := Eq.refl true
theorem s3_edge_chk_26 : checkRangeFast (s3_checkEdgeOne) 2055 97 = true := Eq.refl true
theorem s3_edge_chk_30 : checkRangeFast (s3_checkEdgeOne) 2443 97 = true := Eq.refl true
theorem s3_edge_chk_34 : checkRangeFast (s3_checkEdgeOne) 2779 23 = true := Eq.refl true
theorem s3_edge_chk_38 : checkRangeFast (s3_checkEdgeOne) 3087 95 = true := Eq.refl true
theorem s3_edge_chk_42 : checkRangeFast (s3_checkEdgeOne) 3467 95 = true := Eq.refl true
theorem s3_edge_chk_46 : checkRangeFast (s3_checkEdgeOne) 3847 83 = true := Eq.refl true
theorem s3_edge_chk_50 : checkRangeFast (s3_checkEdgeOne) 4186 93 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleS3
