module

public import Erdos1066.Lower19_72_CertRule_S3_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleS3

open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleFastV2

set_option maxRecDepth 200000

theorem s3_vecs0 : s3_vecs.get 0 = .e := rfl
theorem s3_pools0 : s3_pools.get 0 = [0] := rfl
theorem s3_o6_0 : s3_o6PoolsI.get 0 = [] := rfl
theorem s3_mid_0 : s3_midPoolsI.get 0 = [] := rfl
theorem s3_phBR0Tbl_ok : checkRangeFast s3_checkPhBR0TblRow 0 20 = true := Eq.refl true
theorem s3_meta_chk_0 : checkRangeFast (s3_checkMetaOne) 0 374 = true := Eq.refl true
theorem s3_meta_chk_4 : checkRangeFast (s3_checkMetaOne) 1496 374 = true := Eq.refl true
theorem s3_meta_chk_8 : checkRangeFast (s3_checkMetaOne) 2992 374 = true := Eq.refl true
theorem s3_meta_chk_12 : checkRangeFast (s3_checkMetaOne) 4485 373 = true := Eq.refl true
theorem s3_tgt_chk_0 : checkRangeFast (s3_checkTgtOne) 0 694 = true := Eq.refl true
theorem s3_tgt_chk_4 : checkRangeFast (s3_checkTgtOne) 2776 694 = true := Eq.refl true
theorem s3_outPool_chk_0 : checkRangeFast (s3_checkOutPoolOne) 0 237 = true := Eq.refl true
theorem s3_outPool_chk_4 : checkRangeFast (s3_checkOutPoolOne) 945 236 = true := Eq.refl true
theorem s3_outPool_chk_8 : checkRangeFast (s3_checkOutPoolOne) 1889 236 = true := Eq.refl true
theorem s3_stbl_chk_0 : checkRangeFast (checkStepTblRow s3_stMap s3_rcps s3_stepTbl s3_Ns) 0 9 = true := Eq.refl true
theorem s3_stbl_chk_4 : checkRangeFast (checkStepTblRow s3_stMap s3_rcps s3_stepTbl s3_Ns) 36 9 = true := Eq.refl true
theorem s3_exttbl_chk_0 : checkRangeFast (s3_checkExtTblRow) 0 16 = true := Eq.refl true
theorem s3_exttbl_chk_4 : checkRangeFast (s3_checkExtTblRow) 64 16 = true := Eq.refl true
theorem s3_eo6tbl_chk_0 : checkRangeFast (s3_checkExtO6TblRow) 0 8 = true := Eq.refl true
theorem s3_m5tbl_chk_0 : checkRangeFast (s3_checkBrM5TblRow) 0 12 = true := Eq.refl true
theorem s3_m5tbl_chk_4 : checkRangeFast (s3_checkBrM5TblRow) 84 12 = true := Eq.refl true
theorem s3_m5tbl_chk_8 : checkRangeFast (s3_checkBrM5TblRow) 169 20 = true := Eq.refl true
theorem s3_m5tbl_chk_12 : checkRangeFast (s3_checkBrM5TblRow) 249 20 = true := Eq.refl true
theorem s3_m5tbl_chk_16 : checkRangeFast (s3_checkBrM5TblRow) 329 18 = true := Eq.refl true
theorem s3_m5tbl_chk_20 : checkRangeFast (s3_checkBrM5TblRow) 404 10 = true := Eq.refl true
theorem s3_m5tbl_chk_24 : checkRangeFast (s3_checkBrM5TblRow) 463 18 = true := Eq.refl true
theorem s3_m5tbl_chk_28 : checkRangeFast (s3_checkBrM5TblRow) 527 16 = true := Eq.refl true
theorem s3_m5tbl_chk_32 : checkRangeFast (s3_checkBrM5TblRow) 583 10 = true := Eq.refl true
theorem s3_m5tbl_chk_36 : checkRangeFast (s3_checkBrM5TblRow) 631 9 = true := Eq.refl true
theorem s3_phATbl_chk_0 : checkRangeFast (s3_checkPhATblRow) 0 10 = true := Eq.refl true
theorem s3_phATbl_chk_4 : checkRangeFast (s3_checkPhATblRow) 40 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_0 : checkRangeFast (s3_checkPhBRTblRow) 0 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_4 : checkRangeFast (s3_checkPhBRTblRow) 40 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_8 : checkRangeFast (s3_checkPhBRTblRow) 80 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_12 : checkRangeFast (s3_checkPhBRTblRow) 120 10 = true := Eq.refl true
theorem s3_vst_chk_0 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 0 44 = true := Eq.refl true
theorem s3_vst_chk_4 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 218 75 = true := Eq.refl true
theorem s3_vst_chk_8 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 405 47 = true := Eq.refl true
theorem s3_vst_chk_12 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 553 53 = true := Eq.refl true
theorem s3_vst_chk_16 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 778 40 = true := Eq.refl true
theorem s3_vst_chk_20 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1026 59 = true := Eq.refl true
theorem s3_vst_chk_24 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1307 67 = true := Eq.refl true
theorem s3_vst_chk_28 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1583 62 = true := Eq.refl true
theorem s3_vst_chk_32 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1912 69 = true := Eq.refl true
theorem s3_vst_chk_36 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2187 49 = true := Eq.refl true
theorem s3_vst_chk_40 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2496 85 = true := Eq.refl true
theorem s3_vst_chk_44 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2918 79 = true := Eq.refl true
theorem s3_vst_chk_48 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3221 68 = true := Eq.refl true
theorem s3_vst_chk_52 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3542 71 = true := Eq.refl true
theorem s3_vst_chk_56 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3965 92 = true := Eq.refl true
theorem s3_vst_chk_60 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 4635 174 = true := Eq.refl true
theorem s3_vst_chk_64 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5107 102 = true := Eq.refl true
theorem s3_vst_chk_68 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5671 56 = true := Eq.refl true
theorem s3_vst_chk_72 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5851 34 = true := Eq.refl true
theorem s3_vst_chk_76 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5995 29 = true := Eq.refl true
theorem s3_vst_chk_80 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6189 51 = true := Eq.refl true
theorem s3_vst_chk_84 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6344 29 = true := Eq.refl true
theorem s3_vst_chk_88 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6544 59 = true := Eq.refl true
theorem s3_vst_chk_92 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6762 42 = true := Eq.refl true
theorem s3_vst_chk_96 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6931 42 = true := Eq.refl true
theorem s3_vst_chk_100 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7119 39 = true := Eq.refl true
theorem s3_vst_chk_104 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7340 61 = true := Eq.refl true
theorem s3_vst_chk_108 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7570 56 = true := Eq.refl true
theorem s3_vst_chk_112 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7822 51 = true := Eq.refl true
theorem s3_vst_chk_116 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8025 33 = true := Eq.refl true
theorem s3_vst_chk_120 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8296 79 = true := Eq.refl true
theorem s3_vst_chk_124 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8581 20 = true := Eq.refl true
theorem s3_vst_chk_128 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8702 23 = true := Eq.refl true
theorem s3_vst_chk_132 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8902 103 = true := Eq.refl true
theorem s3_vst_chk_136 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9187 32 = true := Eq.refl true
theorem s3_vst_chk_140 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9377 61 = true := Eq.refl true
theorem s3_vst_chk_144 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9559 70 = true := Eq.refl true
theorem s3_vst_chk_148 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9794 72 = true := Eq.refl true
theorem s3_vst_chk_152 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10053 49 = true := Eq.refl true
theorem s3_vst_chk_156 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10305 60 = true := Eq.refl true
theorem s3_vst_chk_160 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10576 68 = true := Eq.refl true
theorem s3_vst_chk_164 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10855 84 = true := Eq.refl true
theorem s3_vst_chk_168 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11157 66 = true := Eq.refl true
theorem s3_vst_chk_172 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11404 119 = true := Eq.refl true
theorem s3_vst_chk_176 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11721 72 = true := Eq.refl true
theorem s3_vst_chk_180 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12011 63 = true := Eq.refl true
theorem s3_vst_chk_184 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12249 36 = true := Eq.refl true
theorem s3_vst_chk_188 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12462 57 = true := Eq.refl true
theorem s3_vst_chk_192 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12688 50 = true := Eq.refl true
theorem s3_vst_chk_196 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12914 59 = true := Eq.refl true
theorem s3_vst_chk_200 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13237 89 = true := Eq.refl true
theorem s3_vst_chk_204 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13532 34 = true := Eq.refl true
theorem s3_vst_chk_208 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13772 102 = true := Eq.refl true
theorem s3_vst_chk_212 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 14146 95 = true := Eq.refl true
theorem s3_vst_chk_216 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 14535 106 = true := Eq.refl true
theorem s3_vst_chk_220 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 14926 107 = true := Eq.refl true
theorem s3_vst_chk_224 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 15382 111 = true := Eq.refl true
theorem s3_vst_chk_228 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 15728 82 = true := Eq.refl true
theorem s3_vst_chk_232 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 16405 132 = true := Eq.refl true
theorem s3_vst_chk_236 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 16850 82 = true := Eq.refl true
theorem s3_vst_chk_240 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 17220 82 = true := Eq.refl true
theorem s3_vst_chk_244 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 17660 94 = true := Eq.refl true
theorem s3_vst_chk_248 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 18274 162 = true := Eq.refl true
theorem s3_vst_chk_252 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 18745 148 = true := Eq.refl true
theorem s3_vst_chk_256 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19251 75 = true := Eq.refl true
theorem s3_vst_chk_260 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19609 94 = true := Eq.refl true
theorem s3_vst_chk_264 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19948 117 = true := Eq.refl true
theorem s3_vst_chk_268 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20308 95 = true := Eq.refl true
theorem s3_vst_chk_272 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20641 114 = true := Eq.refl true
theorem s3_vst_chk_276 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20953 64 = true := Eq.refl true
theorem s3_vst_chk_280 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 21267 69 = true := Eq.refl true
theorem s3_vst_chk_284 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 21660 141 = true := Eq.refl true
theorem s3_vst_chk_288 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 22169 122 = true := Eq.refl true
theorem s3_vst_chk_292 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 22736 186 = true := Eq.refl true
theorem s3_vst_chk_296 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 23399 81 = true := Eq.refl true
theorem s3_vst_chk_300 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 23716 61 = true := Eq.refl true
theorem s3_vst_chk_304 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24040 92 = true := Eq.refl true
theorem s3_vst_chk_308 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24354 53 = true := Eq.refl true
theorem s3_vst_chk_312 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24754 108 = true := Eq.refl true
theorem s3_vst_chk_316 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25061 40 = true := Eq.refl true
theorem s3_vst_chk_320 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25337 102 = true := Eq.refl true
theorem s3_vst_chk_324 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25619 86 = true := Eq.refl true
theorem s3_vst_chk_328 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25930 75 = true := Eq.refl true
theorem s3_vst_chk_332 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26285 86 = true := Eq.refl true
theorem s3_vst_chk_336 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26672 104 = true := Eq.refl true
theorem s3_vst_chk_340 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27057 85 = true := Eq.refl true
theorem s3_vst_chk_344 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27331 72 = true := Eq.refl true
theorem s3_vst_chk_348 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27595 72 = true := Eq.refl true
theorem s3_vst_chk_352 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27923 117 = true := Eq.refl true
theorem s3_vst_chk_356 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28293 114 = true := Eq.refl true
theorem s3_vst_chk_360 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28632 101 = true := Eq.refl true
theorem s3_vst_chk_364 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 29054 101 = true := Eq.refl true
theorem s3_vst_chk_368 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 29504 119 = true := Eq.refl true
theorem s3_vst_chk_372 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 30006 126 = true := Eq.refl true
theorem s3_vst_chk_376 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 30468 93 = true := Eq.refl true
theorem s3_vst_chk_380 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 31146 100 = true := Eq.refl true
theorem s3_vst_chk_384 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 31550 118 = true := Eq.refl true
theorem s3_vst_chk_388 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32173 131 = true := Eq.refl true
theorem s3_vst_chk_392 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32638 59 = true := Eq.refl true
theorem s3_vst_chk_396 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32874 59 = true := Eq.refl true
theorem s3_vst_chk_400 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33126 106 = true := Eq.refl true
theorem s3_vst_chk_404 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33434 107 = true := Eq.refl true
theorem s3_vst_chk_408 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33806 109 = true := Eq.refl true
theorem s3_vst_chk_412 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34156 75 = true := Eq.refl true
theorem s3_vst_chk_416 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34482 86 = true := Eq.refl true
theorem s3_vst_chk_420 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34779 78 = true := Eq.refl true
theorem s3_vst_chk_424 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35237 111 = true := Eq.refl true
theorem s3_vst_chk_428 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35612 81 = true := Eq.refl true
theorem s3_vst_chk_432 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35946 120 = true := Eq.refl true
theorem s3_vst_chk_436 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 36335 91 = true := Eq.refl true
theorem s3_vst_chk_440 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 36765 136 = true := Eq.refl true
theorem s3_vst_chk_444 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37257 92 = true := Eq.refl true
theorem s3_vst_chk_448 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37572 95 = true := Eq.refl true
theorem s3_vst_chk_452 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37893 85 = true := Eq.refl true
theorem s3_vst_chk_456 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 38273 206 = true := Eq.refl true
theorem s3_vst_chk_460 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 38762 111 = true := Eq.refl true
theorem s3_vst_chk_464 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 39228 121 = true := Eq.refl true
theorem s3_vst_chk_468 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 39742 110 = true := Eq.refl true
theorem s3_vst_chk_472 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 40233 94 = true := Eq.refl true
theorem s3_vst_chk_476 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 40605 176 = true := Eq.refl true
theorem s3_vst_chk_480 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 41425 96 = true := Eq.refl true
theorem s3_vst_chk_484 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 41856 143 = true := Eq.refl true
theorem s3_vst_chk_488 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 42374 309 = true := Eq.refl true
theorem s3_vst_chk_492 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 43121 185 = true := Eq.refl true
theorem s3_vst_chk_496 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 43579 102 = true := Eq.refl true
theorem s3_vst_chk_500 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 43991 78 = true := Eq.refl true
theorem s3_vst_chk_504 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44385 97 = true := Eq.refl true
theorem s3_vst_chk_508 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44784 108 = true := Eq.refl true
theorem s3_vst_chk_512 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 45240 114 = true := Eq.refl true
theorem s3_vst_chk_516 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 45611 76 = true := Eq.refl true
theorem s3_vst_chk_520 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 45961 92 = true := Eq.refl true
theorem s3_vst_chk_524 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 46453 97 = true := Eq.refl true
theorem s3_vst_chk_528 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 46930 158 = true := Eq.refl true
theorem s3_vst_chk_532 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 47519 122 = true := Eq.refl true
theorem s3_vst_chk_536 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 48101 136 = true := Eq.refl true
theorem s3_vst_chk_540 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 48721 115 = true := Eq.refl true
theorem s3_vst_chk_544 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49091 123 = true := Eq.refl true
theorem s3_vst_chk_548 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49473 139 = true := Eq.refl true
theorem s3_vst_chk_552 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49881 96 = true := Eq.refl true
theorem s3_vst_chk_556 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 50302 83 = true := Eq.refl true
theorem s3_vst_chk_560 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 50646 122 = true := Eq.refl true
theorem s3_vst_chk_564 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 51093 127 = true := Eq.refl true
theorem s3_vst_chk_568 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 51597 138 = true := Eq.refl true
theorem s3_vst_chk_572 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 52162 114 = true := Eq.refl true
theorem s3_vst_chk_576 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 52747 107 = true := Eq.refl true
theorem s3_vst_chk_580 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 53188 85 = true := Eq.refl true
theorem s3_vst_chk_584 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 53587 106 = true := Eq.refl true
theorem s3_vst_chk_588 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54024 102 = true := Eq.refl true
theorem s3_vst_chk_592 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54373 61 = true := Eq.refl true
theorem s3_vst_chk_596 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54761 93 = true := Eq.refl true
theorem s3_vst_chk_600 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 55122 71 = true := Eq.refl true
theorem s3_vst_chk_604 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 55484 135 = true := Eq.refl true
theorem s3_vst_chk_608 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 55970 77 = true := Eq.refl true
theorem s3_vst_chk_612 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56425 95 = true := Eq.refl true
theorem s3_vst_chk_616 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56781 81 = true := Eq.refl true
theorem s3_vst_chk_620 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 57121 80 = true := Eq.refl true
theorem s3_vst_chk_624 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 57461 94 = true := Eq.refl true
theorem s3_vst_chk_628 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 57956 115 = true := Eq.refl true
theorem s3_vst_chk_632 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 58333 115 = true := Eq.refl true
theorem s3_vst_chk_636 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 58808 108 = true := Eq.refl true
theorem s3_vst_chk_640 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 59275 130 = true := Eq.refl true
theorem s3_vst_chk_644 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 59780 143 = true := Eq.refl true
theorem s3_vst_chk_648 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 60271 341 = true := Eq.refl true
theorem s3_vst_chk_652 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 61089 131 = true := Eq.refl true
theorem s3_vst_chk_656 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 61574 122 = true := Eq.refl true
theorem s3_vst_chk_660 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 62263 149 = true := Eq.refl true
theorem s3_vst_chk_664 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 62701 97 = true := Eq.refl true
theorem s3_vst_chk_668 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63092 123 = true := Eq.refl true
theorem s3_vst_chk_672 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63511 92 = true := Eq.refl true
theorem s3_vst_chk_676 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63904 92 = true := Eq.refl true
theorem s3_vst_chk_680 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 64350 111 = true := Eq.refl true
theorem s3_vst_chk_684 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 64749 73 = true := Eq.refl true
theorem s3_vst_chk_688 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 65091 96 = true := Eq.refl true
theorem s3_vst_chk_692 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 65568 99 = true := Eq.refl true
theorem s3_vst_chk_696 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 66061 116 = true := Eq.refl true
theorem s3_vst_chk_700 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 66569 130 = true := Eq.refl true
theorem s3_vst_chk_704 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 67123 138 = true := Eq.refl true
theorem s3_vst_chk_708 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 67627 115 = true := Eq.refl true
theorem s3_vst_chk_712 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 68381 117 = true := Eq.refl true
theorem s3_vst_chk_716 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 68874 114 = true := Eq.refl true
theorem s3_vst_chk_720 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 69586 158 = true := Eq.refl true
theorem s3_vst_chk_724 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 70064 110 = true := Eq.refl true
theorem s3_pe_chk_0 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 0 123 = true := Eq.refl true
theorem s3_pe_chk_4 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 310 104 = true := Eq.refl true
theorem s3_pe_chk_8 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 575 43 = true := Eq.refl true
theorem s3_pe_chk_12 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 753 59 = true := Eq.refl true
theorem s3_pe_chk_16 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1011 65 = true := Eq.refl true
theorem s3_pe_chk_20 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1273 52 = true := Eq.refl true
theorem s3_pe_chk_24 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1500 124 = true := Eq.refl true
theorem s3_pe_chk_28 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1883 32 = true := Eq.refl true
theorem s3_pe_chk_32 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2130 85 = true := Eq.refl true
theorem s3_pe_chk_36 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2402 47 = true := Eq.refl true
theorem s3_pe_chk_40 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2631 93 = true := Eq.refl true
theorem s3_pe_chk_44 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2823 25 = true := Eq.refl true
theorem s3_pe_chk_48 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2957 46 = true := Eq.refl true
theorem s3_pe_chk_52 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3118 40 = true := Eq.refl true
theorem s3_pe_chk_56 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3282 38 = true := Eq.refl true
theorem s3_pe_chk_60 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3456 26 = true := Eq.refl true
theorem s3_pe_chk_64 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3603 89 = true := Eq.refl true
theorem s3_pe_chk_68 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3874 31 = true := Eq.refl true
theorem s3_pe_chk_72 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4003 41 = true := Eq.refl true
theorem s3_pe_chk_76 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4125 84 = true := Eq.refl true
theorem s3_pe_chk_80 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4366 45 = true := Eq.refl true
theorem s3_pe_chk_84 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4727 86 = true := Eq.refl true
theorem s3_pe_chk_88 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5036 48 = true := Eq.refl true
theorem s3_pe_chk_92 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5370 77 = true := Eq.refl true
theorem s3_pe_chk_96 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5512 22 = true := Eq.refl true
theorem s3_pe_chk_100 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5604 20 = true := Eq.refl true
theorem s3_pe_chk_104 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5809 72 = true := Eq.refl true
theorem s3_pe_chk_108 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6088 74 = true := Eq.refl true
theorem s3_pe_chk_112 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6285 43 = true := Eq.refl true
theorem s3_pe_chk_116 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6461 47 = true := Eq.refl true
theorem s3_pe_chk_120 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6675 46 = true := Eq.refl true
theorem s3_pe_chk_124 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6875 35 = true := Eq.refl true
theorem s3_pe_chk_128 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7014 40 = true := Eq.refl true
theorem s3_pe_chk_132 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7242 140 = true := Eq.refl true
theorem s3_pe_chk_136 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7669 69 = true := Eq.refl true
theorem s3_pe_chk_140 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7993 22 = true := Eq.refl true
theorem s3_pe_chk_144 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8110 33 = true := Eq.refl true
theorem s3_pe_chk_148 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8268 72 = true := Eq.refl true
theorem s3_pe_chk_152 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8487 109 = true := Eq.refl true
theorem s3_pe_chk_156 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8779 74 = true := Eq.refl true
theorem s3_pe_chk_160 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9043 41 = true := Eq.refl true
theorem s3_pe_chk_164 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9212 39 = true := Eq.refl true
theorem s3_pe_chk_168 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9371 70 = true := Eq.refl true
theorem s3_pe_chk_172 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9558 126 = true := Eq.refl true
theorem s3_pe_chk_176 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9781 28 = true := Eq.refl true
theorem s3_pe_chk_180 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9906 18 = true := Eq.refl true
theorem s3_pe_chk_184 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10080 58 = true := Eq.refl true
theorem s3_pe_chk_188 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10274 63 = true := Eq.refl true
theorem s3_pe_chk_192 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10581 112 = true := Eq.refl true
theorem s3_pe_chk_196 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10968 56 = true := Eq.refl true
theorem s3_pe_chk_200 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11228 68 = true := Eq.refl true
theorem s3_pe_chk_204 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11439 30 = true := Eq.refl true
theorem s3_pe_chk_208 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11538 65 = true := Eq.refl true
theorem s3_pe_chk_212 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11857 60 = true := Eq.refl true
theorem s3_pe_chk_216 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12108 126 = true := Eq.refl true
theorem s3_pe_chk_220 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12364 40 = true := Eq.refl true
theorem s3_pe_chk_224 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12543 53 = true := Eq.refl true
theorem s3_pe_chk_228 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12761 41 = true := Eq.refl true
theorem s3_pe_chk_232 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12992 45 = true := Eq.refl true
theorem s3_pe_chk_236 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13288 30 = true := Eq.refl true
theorem s3_pe_chk_240 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13435 41 = true := Eq.refl true
theorem s3_pe_chk_244 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13610 56 = true := Eq.refl true
theorem s3_pe_chk_248 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13857 163 = true := Eq.refl true
theorem s3_pe_chk_252 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14309 99 = true := Eq.refl true
theorem s3_pe_chk_256 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14622 124 = true := Eq.refl true
theorem s3_pe_chk_260 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14839 29 = true := Eq.refl true
theorem s3_pe_chk_264 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14972 52 = true := Eq.refl true
theorem s3_pe_chk_268 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15374 74 = true := Eq.refl true
theorem s3_pe_chk_272 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15671 52 = true := Eq.refl true
theorem s3_pe_chk_276 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15847 43 = true := Eq.refl true
theorem s3_pe_chk_280 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16041 50 = true := Eq.refl true
theorem s3_pe_chk_284 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16351 44 = true := Eq.refl true
theorem s3_pe_chk_288 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16523 35 = true := Eq.refl true
theorem s3_pe_chk_292 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16724 62 = true := Eq.refl true
theorem s3_pe_chk_296 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17057 75 = true := Eq.refl true
theorem s3_pe_chk_300 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17394 92 = true := Eq.refl true
theorem s3_pe_chk_304 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17725 34 = true := Eq.refl true
theorem s3_pe_chk_308 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17868 100 = true := Eq.refl true
theorem s3_pe_chk_312 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18229 25 = true := Eq.refl true
theorem s3_pe_chk_316 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18386 40 = true := Eq.refl true
theorem s3_pe_chk_320 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18575 42 = true := Eq.refl true
theorem s3_pe_chk_324 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18819 47 = true := Eq.refl true
theorem s3_pe_chk_328 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18982 65 = true := Eq.refl true
theorem s3_pe_chk_332 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19210 136 = true := Eq.refl true
theorem s3_pe_chk_336 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19643 57 = true := Eq.refl true
theorem s3_pe_chk_340 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19920 92 = true := Eq.refl true
theorem s3_pe_chk_344 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20121 38 = true := Eq.refl true
theorem s3_pe_chk_348 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20418 113 = true := Eq.refl true
theorem s3_pe_chk_352 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20754 48 = true := Eq.refl true
theorem s3_pe_chk_356 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20963 64 = true := Eq.refl true
theorem s3_pe_chk_360 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21157 29 = true := Eq.refl true
theorem s3_pe_chk_364 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21269 28 = true := Eq.refl true
theorem s3_pe_chk_368 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21389 49 = true := Eq.refl true
theorem s3_pe_chk_372 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21550 27 = true := Eq.refl true
theorem s3_pe_chk_376 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21742 116 = true := Eq.refl true
theorem s3_pe_chk_380 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21937 9 = true := Eq.refl true
theorem s3_pe_chk_384 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22021 32 = true := Eq.refl true
theorem s3_pe_chk_388 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22117 16 = true := Eq.refl true
theorem s3_pe_chk_392 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22272 54 = true := Eq.refl true
theorem s3_pe_chk_396 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22467 35 = true := Eq.refl true
theorem s3_pe_chk_400 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22757 50 = true := Eq.refl true
theorem s3_pe_chk_404 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22992 60 = true := Eq.refl true
theorem s3_pe_chk_408 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23199 58 = true := Eq.refl true
theorem s3_pe_chk_412 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23434 94 = true := Eq.refl true
theorem s3_pe_chk_416 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23568 16 = true := Eq.refl true
theorem s3_pe_chk_420 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23634 7 = true := Eq.refl true
theorem s3_pe_chk_424 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23697 28 = true := Eq.refl true
theorem s3_pe_chk_428 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23949 69 = true := Eq.refl true
theorem s3_pe_chk_432 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24260 23 = true := Eq.refl true
theorem s3_pe_chk_436 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24423 43 = true := Eq.refl true
theorem s3_pe_chk_440 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24577 48 = true := Eq.refl true
theorem s3_pe_chk_444 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24755 41 = true := Eq.refl true
theorem s3_pe_chk_448 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25060 32 = true := Eq.refl true
theorem s3_pe_chk_452 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25189 39 = true := Eq.refl true
theorem s3_pe_chk_456 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25301 82 = true := Eq.refl true
theorem s3_pe_chk_460 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25539 53 = true := Eq.refl true
theorem s3_pe_chk_464 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25828 97 = true := Eq.refl true
theorem s3_pe_chk_468 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26205 49 = true := Eq.refl true
theorem s3_pe_chk_472 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26468 93 = true := Eq.refl true
theorem s3_pe_chk_476 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26679 25 = true := Eq.refl true
theorem s3_pe_chk_480 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26775 25 = true := Eq.refl true
theorem s3_pe_chk_484 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26983 36 = true := Eq.refl true
theorem s3_pe_chk_488 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 27219 87 = true := Eq.refl true
theorem s3_node_chk_0 : checkRangeFast (s3_checkNodeAll) 0 396 = true := Eq.refl true
theorem s3_node_chk_4 : checkRangeFast (s3_checkNodeAll) 1600 365 = true := Eq.refl true
theorem s3_node_chk_8 : checkRangeFast (s3_checkNodeAll) 3058 426 = true := Eq.refl true
theorem s3_node_chk_12 : checkRangeFast (s3_checkNodeAll) 4768 397 = true := Eq.refl true
theorem s3_node_chk_16 : checkRangeFast (s3_checkNodeAll) 6374 376 = true := Eq.refl true
theorem s3_node_chk_20 : checkRangeFast (s3_checkNodeAll) 7851 399 = true := Eq.refl true
theorem s3_node_chk_24 : checkRangeFast (s3_checkNodeAll) 9539 401 = true := Eq.refl true
theorem s3_node_chk_28 : checkRangeFast (s3_checkNodeAll) 11152 390 = true := Eq.refl true
theorem s3_node_chk_32 : checkRangeFast (s3_checkNodeAll) 12630 386 = true := Eq.refl true
theorem s3_node_chk_36 : checkRangeFast (s3_checkNodeAll) 14303 416 = true := Eq.refl true
theorem s3_node_chk_40 : checkRangeFast (s3_checkNodeAll) 15923 403 = true := Eq.refl true
theorem s3_node_chk_44 : checkRangeFast (s3_checkNodeAll) 17396 391 = true := Eq.refl true
theorem s3_node_chk_48 : checkRangeFast (s3_checkNodeAll) 19075 423 = true := Eq.refl true
theorem s3_node_chk_52 : checkRangeFast (s3_checkNodeAll) 20701 398 = true := Eq.refl true
theorem s3_node_chk_56 : checkRangeFast (s3_checkNodeAll) 22163 394 = true := Eq.refl true
theorem s3_node_chk_60 : checkRangeFast (s3_checkNodeAll) 23843 430 = true := Eq.refl true
theorem s3_node_chk_64 : checkRangeFast (s3_checkNodeAll) 25472 401 = true := Eq.refl true
theorem s3_node_chk_68 : checkRangeFast (s3_checkNodeAll) 26948 382 = true := Eq.refl true
theorem s3_node_chk_72 : checkRangeFast (s3_checkNodeAll) 28609 429 = true := Eq.refl true
theorem s3_node_chk_76 : checkRangeFast (s3_checkNodeAll) 30246 400 = true := Eq.refl true
theorem s3_node_chk_80 : checkRangeFast (s3_checkNodeAll) 31721 404 = true := Eq.refl true
theorem s3_node_chk_84 : checkRangeFast (s3_checkNodeAll) 33377 428 = true := Eq.refl true
theorem s3_node_chk_88 : checkRangeFast (s3_checkNodeAll) 35026 395 = true := Eq.refl true
theorem s3_node_chk_92 : checkRangeFast (s3_checkNodeAll) 36472 427 = true := Eq.refl true
theorem s3_node_chk_96 : checkRangeFast (s3_checkNodeAll) 38144 428 = true := Eq.refl true
theorem s3_node_chk_100 : checkRangeFast (s3_checkNodeAll) 39796 397 = true := Eq.refl true
theorem s3_node_chk_104 : checkRangeFast (s3_checkNodeAll) 41266 397 = true := Eq.refl true
theorem s3_node_chk_108 : checkRangeFast (s3_checkNodeAll) 42909 429 = true := Eq.refl true
theorem s3_node_chk_112 : checkRangeFast (s3_checkNodeAll) 44571 392 = true := Eq.refl true
theorem s3_node_chk_116 : checkRangeFast (s3_checkNodeAll) 46055 377 = true := Eq.refl true
theorem s3_node_chk_120 : checkRangeFast (s3_checkNodeAll) 47672 431 = true := Eq.refl true
theorem s3_node_chk_124 : checkRangeFast (s3_checkNodeAll) 49342 394 = true := Eq.refl true
theorem s3_node_chk_128 : checkRangeFast (s3_checkNodeAll) 50839 364 = true := Eq.refl true
theorem s3_node_chk_132 : checkRangeFast (s3_checkNodeAll) 52436 428 = true := Eq.refl true
theorem s3_node_chk_136 : checkRangeFast (s3_checkNodeAll) 54119 386 = true := Eq.refl true
theorem s3_node_chk_140 : checkRangeFast (s3_checkNodeAll) 55634 331 = true := Eq.refl true
theorem s3_node_chk_144 : checkRangeFast (s3_checkNodeAll) 57203 427 = true := Eq.refl true
theorem s3_node_chk_148 : checkRangeFast (s3_checkNodeAll) 58883 388 = true := Eq.refl true
theorem s3_node_chk_152 : checkRangeFast (s3_checkNodeAll) 60404 329 = true := Eq.refl true
theorem s3_node_chk_156 : checkRangeFast (s3_checkNodeAll) 61961 428 = true := Eq.refl true
theorem s3_node_chk_160 : checkRangeFast (s3_checkNodeAll) 63640 406 = true := Eq.refl true
theorem s3_node_chk_164 : checkRangeFast (s3_checkNodeAll) 65185 335 = true := Eq.refl true
theorem s3_node_chk_168 : checkRangeFast (s3_checkNodeAll) 66718 431 = true := Eq.refl true
theorem s3_node_chk_172 : checkRangeFast (s3_checkNodeAll) 68400 411 = true := Eq.refl true
theorem s3_node_chk_176 : checkRangeFast (s3_checkNodeAll) 69969 338 = true := Eq.refl true
theorem s3_node_chk_180 : checkRangeFast (s3_checkNodeAll) 71481 425 = true := Eq.refl true
theorem s3_node_chk_184 : checkRangeFast (s3_checkNodeAll) 73160 420 = true := Eq.refl true
theorem s3_node_chk_188 : checkRangeFast (s3_checkNodeAll) 74747 342 = true := Eq.refl true
theorem s3_node_chk_192 : checkRangeFast (s3_checkNodeAll) 76235 432 = true := Eq.refl true
theorem s3_node_chk_196 : checkRangeFast (s3_checkNodeAll) 77924 421 = true := Eq.refl true
theorem s3_node_chk_200 : checkRangeFast (s3_checkNodeAll) 79529 334 = true := Eq.refl true
theorem s3_node_chk_204 : checkRangeFast (s3_checkNodeAll) 80989 431 = true := Eq.refl true
theorem s3_node_chk_208 : checkRangeFast (s3_checkNodeAll) 82690 404 = true := Eq.refl true
theorem s3_node_chk_212 : checkRangeFast (s3_checkNodeAll) 84292 339 = true := Eq.refl true
theorem s3_node_chk_216 : checkRangeFast (s3_checkNodeAll) 85739 423 = true := Eq.refl true
theorem s3_vext_chk_0 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 0 863 = true := Eq.refl true
theorem s3_vext_chk_4 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 3738 998 = true := Eq.refl true
theorem s3_vext_chk_8 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 6765 617 = true := Eq.refl true
theorem s3_vext_chk_12 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 9844 952 = true := Eq.refl true
theorem s3_vext_chk_16 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 13387 496 = true := Eq.refl true
theorem s3_vext_chk_20 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 16412 996 = true := Eq.refl true
theorem s3_vext_chk_24 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 20150 935 = true := Eq.refl true
theorem s3_vext_chk_28 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 23735 530 = true := Eq.refl true
theorem s3_vext_chk_32 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 26730 955 = true := Eq.refl true
theorem s3_vext_chk_36 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 29747 655 = true := Eq.refl true
theorem s3_vext_chk_40 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 33151 649 = true := Eq.refl true
theorem s3_vext_chk_44 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 36602 907 = true := Eq.refl true
theorem s3_vext_chk_48 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 39912 993 = true := Eq.refl true
theorem s3_vext_chk_52 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 43767 856 = true := Eq.refl true
theorem s3_vext_chk_56 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 47188 732 = true := Eq.refl true
theorem s3_vext_chk_60 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 50613 699 = true := Eq.refl true
theorem s3_vext_chk_64 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 53633 775 = true := Eq.refl true
theorem s3_vext_chk_68 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 57353 853 = true := Eq.refl true
theorem s3_vext_chk_72 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 60479 997 = true := Eq.refl true
theorem s3_vext_chk_76 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 64453 997 = true := Eq.refl true
theorem s3_vext_chk_80 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 68301 996 = true := Eq.refl true
theorem s3_eo6_chk_0 : checkRangeFast (s3_checkExtO6At) 0 96 = true := Eq.refl true
theorem s3_eo6_chk_4 : checkRangeFast (s3_checkExtO6At) 256 82 = true := Eq.refl true
theorem s3_eo6_chk_8 : checkRangeFast (s3_checkExtO6At) 507 46 = true := Eq.refl true
theorem s3_eo6_chk_12 : checkRangeFast (s3_checkExtO6At) 743 21 = true := Eq.refl true
theorem s3_eo6_chk_16 : checkRangeFast (s3_checkExtO6At) 921 57 = true := Eq.refl true
theorem s3_eo6_chk_20 : checkRangeFast (s3_checkExtO6At) 1140 49 = true := Eq.refl true
theorem s3_eo6_chk_24 : checkRangeFast (s3_checkExtO6At) 1347 33 = true := Eq.refl true
theorem s3_eo6_chk_28 : checkRangeFast (s3_checkExtO6At) 1514 61 = true := Eq.refl true
theorem s3_eo6_chk_32 : checkRangeFast (s3_checkExtO6At) 1712 32 = true := Eq.refl true
theorem s3_eo6_chk_36 : checkRangeFast (s3_checkExtO6At) 1889 15 = true := Eq.refl true
theorem s3_eo6_chk_40 : checkRangeFast (s3_checkExtO6At) 2020 40 = true := Eq.refl true
theorem s3_eo6_chk_44 : checkRangeFast (s3_checkExtO6At) 2144 41 = true := Eq.refl true
theorem s3_eo6_chk_48 : checkRangeFast (s3_checkExtO6At) 2256 52 = true := Eq.refl true
theorem s3_eo6_chk_52 : checkRangeFast (s3_checkExtO6At) 2395 8 = true := Eq.refl true
theorem s3_eo6_chk_56 : checkRangeFast (s3_checkExtO6At) 2468 49 = true := Eq.refl true
theorem s3_eo6_chk_60 : checkRangeFast (s3_checkExtO6At) 2630 29 = true := Eq.refl true
theorem s3_eo6_chk_64 : checkRangeFast (s3_checkExtO6At) 2758 25 = true := Eq.refl true
theorem s3_eo6_chk_68 : checkRangeFast (s3_checkExtO6At) 2905 11 = true := Eq.refl true
theorem s3_eo6_chk_72 : checkRangeFast (s3_checkExtO6At) 3012 31 = true := Eq.refl true
theorem s3_eo6_chk_76 : checkRangeFast (s3_checkExtO6At) 3124 22 = true := Eq.refl true
theorem s3_eo6_chk_80 : checkRangeFast (s3_checkExtO6At) 3228 31 = true := Eq.refl true
theorem s3_eo6_chk_84 : checkRangeFast (s3_checkExtO6At) 3303 39 = true := Eq.refl true
theorem s3_eo6_chk_88 : checkRangeFast (s3_checkExtO6At) 3439 41 = true := Eq.refl true
theorem s3_eo6_chk_92 : checkRangeFast (s3_checkExtO6At) 3562 17 = true := Eq.refl true
theorem s3_eo6_chk_96 : checkRangeFast (s3_checkExtO6At) 3706 28 = true := Eq.refl true
theorem s3_eo6_chk_100 : checkRangeFast (s3_checkExtO6At) 3805 27 = true := Eq.refl true
theorem s3_eo6_chk_104 : checkRangeFast (s3_checkExtO6At) 3952 8 = true := Eq.refl true
theorem s3_eo6_chk_108 : checkRangeFast (s3_checkExtO6At) 4011 15 = true := Eq.refl true
theorem s3_m5_chk_0 : checkRangeFast (s3_checkMid5At) 0 39 = true := Eq.refl true
theorem s3_m5_chk_4 : checkRangeFast (s3_checkMid5At) 143 39 = true := Eq.refl true
theorem s3_m5_chk_8 : checkRangeFast (s3_checkMid5At) 286 33 = true := Eq.refl true
theorem s3_m5_chk_12 : checkRangeFast (s3_checkMid5At) 421 35 = true := Eq.refl true
theorem s3_m5_chk_16 : checkRangeFast (s3_checkMid5At) 564 32 = true := Eq.refl true
theorem s3_m5_chk_20 : checkRangeFast (s3_checkMid5At) 702 37 = true := Eq.refl true
theorem s3_m5_chk_24 : checkRangeFast (s3_checkMid5At) 843 33 = true := Eq.refl true
theorem s3_m5_chk_28 : checkRangeFast (s3_checkMid5At) 977 42 = true := Eq.refl true
theorem s3_m5_chk_32 : checkRangeFast (s3_checkMid5At) 1123 34 = true := Eq.refl true
theorem s3_m5_chk_36 : checkRangeFast (s3_checkMid5At) 1260 35 = true := Eq.refl true
theorem s3_m5_chk_40 : checkRangeFast (s3_checkMid5At) 1375 11 = true := Eq.refl true
theorem s3_m5_chk_44 : checkRangeFast (s3_checkMid5At) 1414 11 = true := Eq.refl true
theorem s3_m5_chk_48 : checkRangeFast (s3_checkMid5At) 1451 7 = true := Eq.refl true
theorem s3_m5_chk_52 : checkRangeFast (s3_checkMid5At) 1487 9 = true := Eq.refl true
theorem s3_m5_chk_56 : checkRangeFast (s3_checkMid5At) 1522 12 = true := Eq.refl true
theorem s3_m5_chk_60 : checkRangeFast (s3_checkMid5At) 1564 9 = true := Eq.refl true
theorem s3_m5_chk_64 : checkRangeFast (s3_checkMid5At) 1605 7 = true := Eq.refl true
theorem s3_m5_chk_68 : checkRangeFast (s3_checkMid5At) 1633 11 = true := Eq.refl true
theorem s3_m5_chk_72 : checkRangeFast (s3_checkMid5At) 1676 5 = true := Eq.refl true
theorem s3_m5_chk_76 : checkRangeFast (s3_checkMid5At) 1712 10 = true := Eq.refl true
theorem s3_m5_chk_80 : checkRangeFast (s3_checkMid5At) 1751 11 = true := Eq.refl true
theorem s3_m5_chk_84 : checkRangeFast (s3_checkMid5At) 1784 7 = true := Eq.refl true
theorem s3_m5_chk_88 : checkRangeFast (s3_checkMid5At) 1822 10 = true := Eq.refl true
theorem s3_m5_chk_92 : checkRangeFast (s3_checkMid5At) 1860 9 = true := Eq.refl true
theorem s3_m5_chk_96 : checkRangeFast (s3_checkMid5At) 1899 10 = true := Eq.refl true
theorem s3_m5_chk_100 : checkRangeFast (s3_checkMid5At) 1938 4 = true := Eq.refl true
theorem s3_m5_chk_104 : checkRangeFast (s3_checkMid5At) 1970 11 = true := Eq.refl true
theorem s3_m5_chk_108 : checkRangeFast (s3_checkMid5At) 2007 9 = true := Eq.refl true
theorem s3_m5_chk_112 : checkRangeFast (s3_checkMid5At) 2048 8 = true := Eq.refl true
theorem s3_m5_chk_116 : checkRangeFast (s3_checkMid5At) 2088 11 = true := Eq.refl true
theorem s3_m5_chk_120 : checkRangeFast (s3_checkMid5At) 2117 12 = true := Eq.refl true
theorem s3_m5_chk_124 : checkRangeFast (s3_checkMid5At) 2157 11 = true := Eq.refl true
theorem s3_m5_chk_128 : checkRangeFast (s3_checkMid5At) 2194 11 = true := Eq.refl true
theorem s3_m5_chk_132 : checkRangeFast (s3_checkMid5At) 2232 10 = true := Eq.refl true
theorem s3_m5_chk_136 : checkRangeFast (s3_checkMid5At) 2266 7 = true := Eq.refl true
theorem s3_m5_chk_140 : checkRangeFast (s3_checkMid5At) 2302 8 = true := Eq.refl true
theorem s3_m5_chk_144 : checkRangeFast (s3_checkMid5At) 2337 12 = true := Eq.refl true
theorem s3_m5_chk_148 : checkRangeFast (s3_checkMid5At) 2378 7 = true := Eq.refl true
theorem s3_m5_chk_152 : checkRangeFast (s3_checkMid5At) 2416 9 = true := Eq.refl true
theorem s3_m5_chk_156 : checkRangeFast (s3_checkMid5At) 2443 12 = true := Eq.refl true
theorem s3_m5_chk_160 : checkRangeFast (s3_checkMid5At) 2483 10 = true := Eq.refl true
theorem s3_m5_chk_164 : checkRangeFast (s3_checkMid5At) 2516 10 = true := Eq.refl true
theorem s3_m5_chk_168 : checkRangeFast (s3_checkMid5At) 2553 12 = true := Eq.refl true
theorem s3_m5_chk_172 : checkRangeFast (s3_checkMid5At) 2591 4 = true := Eq.refl true
theorem s3_m5_chk_176 : checkRangeFast (s3_checkMid5At) 2623 10 = true := Eq.refl true
theorem s3_m5_chk_180 : checkRangeFast (s3_checkMid5At) 2659 8 = true := Eq.refl true
theorem s3_m5_chk_184 : checkRangeFast (s3_checkMid5At) 2698 8 = true := Eq.refl true
theorem s3_m5_chk_188 : checkRangeFast (s3_checkMid5At) 2736 10 = true := Eq.refl true
theorem s3_m5_chk_192 : checkRangeFast (s3_checkMid5At) 2765 9 = true := Eq.refl true
theorem s3_m5_chk_196 : checkRangeFast (s3_checkMid5At) 2805 8 = true := Eq.refl true
theorem s3_m5_chk_200 : checkRangeFast (s3_checkMid5At) 2843 11 = true := Eq.refl true
theorem s3_m5_chk_204 : checkRangeFast (s3_checkMid5At) 2871 9 = true := Eq.refl true
theorem s3_m5_chk_208 : checkRangeFast (s3_checkMid5At) 2911 7 = true := Eq.refl true
theorem s3_m5_chk_212 : checkRangeFast (s3_checkMid5At) 2948 10 = true := Eq.refl true
theorem s3_m5_chk_216 : checkRangeFast (s3_checkMid5At) 2977 9 = true := Eq.refl true
theorem s3_m5_chk_220 : checkRangeFast (s3_checkMid5At) 3017 7 = true := Eq.refl true
theorem s3_m5_chk_224 : checkRangeFast (s3_checkMid5At) 3054 10 = true := Eq.refl true
theorem s3_m5_chk_228 : checkRangeFast (s3_checkMid5At) 3083 9 = true := Eq.refl true
theorem s3_m5_chk_232 : checkRangeFast (s3_checkMid5At) 3123 7 = true := Eq.refl true
theorem s3_m5_chk_236 : checkRangeFast (s3_checkMid5At) 3160 10 = true := Eq.refl true
theorem s3_m5_chk_240 : checkRangeFast (s3_checkMid5At) 3189 9 = true := Eq.refl true
theorem s3_m5_chk_244 : checkRangeFast (s3_checkMid5At) 3229 7 = true := Eq.refl true
theorem s3_m5_chk_248 : checkRangeFast (s3_checkMid5At) 3265 10 = true := Eq.refl true
theorem s3_m5_chk_252 : checkRangeFast (s3_checkMid5At) 3293 8 = true := Eq.refl true
theorem s3_m5_chk_256 : checkRangeFast (s3_checkMid5At) 3330 10 = true := Eq.refl true
theorem s3_m5_chk_260 : checkRangeFast (s3_checkMid5At) 3366 10 = true := Eq.refl true
theorem s3_m5_chk_264 : checkRangeFast (s3_checkMid5At) 3396 6 = true := Eq.refl true
theorem s3_m5_chk_268 : checkRangeFast (s3_checkMid5At) 3432 10 = true := Eq.refl true
theorem s3_m5_chk_272 : checkRangeFast (s3_checkMid5At) 3469 10 = true := Eq.refl true
theorem s3_m5_chk_276 : checkRangeFast (s3_checkMid5At) 3499 8 = true := Eq.refl true
theorem s3_m5_chk_280 : checkRangeFast (s3_checkMid5At) 3537 10 = true := Eq.refl true
theorem s3_m5_chk_284 : checkRangeFast (s3_checkMid5At) 3573 10 = true := Eq.refl true
theorem s3_m5_chk_288 : checkRangeFast (s3_checkMid5At) 3603 8 = true := Eq.refl true
theorem s3_m5_chk_292 : checkRangeFast (s3_checkMid5At) 3638 10 = true := Eq.refl true
theorem s3_m5_chk_296 : checkRangeFast (s3_checkMid5At) 3673 10 = true := Eq.refl true
theorem s3_m5_chk_300 : checkRangeFast (s3_checkMid5At) 3707 3 = true := Eq.refl true
theorem s3_m5_chk_304 : checkRangeFast (s3_checkMid5At) 3737 9 = true := Eq.refl true
theorem s3_m5_chk_308 : checkRangeFast (s3_checkMid5At) 3773 9 = true := Eq.refl true
theorem s3_m5_chk_312 : checkRangeFast (s3_checkMid5At) 3811 3 = true := Eq.refl true
theorem s3_m5_chk_316 : checkRangeFast (s3_checkMid5At) 3837 9 = true := Eq.refl true
theorem s3_m5_chk_320 : checkRangeFast (s3_checkMid5At) 3873 9 = true := Eq.refl true
theorem s3_m5_chk_324 : checkRangeFast (s3_checkMid5At) 3913 6 = true := Eq.refl true
theorem s3_m5_chk_328 : checkRangeFast (s3_checkMid5At) 3938 11 = true := Eq.refl true
theorem s3_m5_chk_332 : checkRangeFast (s3_checkMid5At) 3975 6 = true := Eq.refl true
theorem s3_m5_chk_336 : checkRangeFast (s3_checkMid5At) 4010 10 = true := Eq.refl true
theorem s3_m5_chk_340 : checkRangeFast (s3_checkMid5At) 4036 8 = true := Eq.refl true
theorem s3_m5_chk_344 : checkRangeFast (s3_checkMid5At) 4072 9 = true := Eq.refl true
theorem s3_m5_chk_348 : checkRangeFast (s3_checkMid5At) 4106 10 = true := Eq.refl true
theorem s3_m5_chk_352 : checkRangeFast (s3_checkMid5At) 4134 8 = true := Eq.refl true
theorem s3_m5_chk_356 : checkRangeFast (s3_checkMid5At) 4169 9 = true := Eq.refl true
theorem s3_m5_chk_360 : checkRangeFast (s3_checkMid5At) 4200 10 = true := Eq.refl true
theorem s3_m5_chk_364 : checkRangeFast (s3_checkMid5At) 4235 3 = true := Eq.refl true
theorem s3_m5_chk_368 : checkRangeFast (s3_checkMid5At) 4257 10 = true := Eq.refl true
theorem s3_m5_chk_372 : checkRangeFast (s3_checkMid5At) 4292 6 = true := Eq.refl true
theorem s3_m5_chk_376 : checkRangeFast (s3_checkMid5At) 4325 9 = true := Eq.refl true
theorem s3_m5_chk_380 : checkRangeFast (s3_checkMid5At) 4348 6 = true := Eq.refl true
theorem s3_m5_chk_384 : checkRangeFast (s3_checkMid5At) 4377 9 = true := Eq.refl true
theorem s3_m5_chk_388 : checkRangeFast (s3_checkMid5At) 4409 7 = true := Eq.refl true
theorem s3_m5_chk_392 : checkRangeFast (s3_checkMid5At) 4442 6 = true := Eq.refl true
theorem s3_m5_chk_396 : checkRangeFast (s3_checkMid5At) 4459 5 = true := Eq.refl true
theorem s3_phA_chk_0 : checkRangeFast (s3_checkPhAAt) 0 26 = true := Eq.refl true
theorem s3_phA_chk_4 : checkRangeFast (s3_checkPhAAt) 95 26 = true := Eq.refl true
theorem s3_phA_chk_8 : checkRangeFast (s3_checkPhAAt) 193 10 = true := Eq.refl true
theorem s3_phA_chk_12 : checkRangeFast (s3_checkPhAAt) 223 7 = true := Eq.refl true
theorem s3_phA_chk_16 : checkRangeFast (s3_checkPhAAt) 247 7 = true := Eq.refl true
theorem s3_phA_chk_20 : checkRangeFast (s3_checkPhAAt) 274 7 = true := Eq.refl true
theorem s3_phA_chk_24 : checkRangeFast (s3_checkPhAAt) 298 5 = true := Eq.refl true
theorem s3_phA_chk_28 : checkRangeFast (s3_checkPhAAt) 325 5 = true := Eq.refl true
theorem s3_phA_chk_32 : checkRangeFast (s3_checkPhAAt) 351 3 = true := Eq.refl true
theorem s3_phA_chk_36 : checkRangeFast (s3_checkPhAAt) 372 7 = true := Eq.refl true
theorem s3_phA_chk_40 : checkRangeFast (s3_checkPhAAt) 398 7 = true := Eq.refl true
theorem s3_phA_chk_44 : checkRangeFast (s3_checkPhAAt) 422 6 = true := Eq.refl true
theorem s3_phA_chk_48 : checkRangeFast (s3_checkPhAAt) 447 7 = true := Eq.refl true
theorem s3_phA_chk_52 : checkRangeFast (s3_checkPhAAt) 471 6 = true := Eq.refl true
theorem s3_phA_chk_56 : checkRangeFast (s3_checkPhAAt) 497 5 = true := Eq.refl true
theorem s3_phA_chk_60 : checkRangeFast (s3_checkPhAAt) 521 2 = true := Eq.refl true
theorem s3_phA_chk_64 : checkRangeFast (s3_checkPhAAt) 540 6 = true := Eq.refl true
theorem s3_phA_chk_68 : checkRangeFast (s3_checkPhAAt) 563 6 = true := Eq.refl true
theorem s3_phA_chk_72 : checkRangeFast (s3_checkPhAAt) 582 4 = true := Eq.refl true
theorem s3_phA_chk_76 : checkRangeFast (s3_checkPhAAt) 604 5 = true := Eq.refl true
theorem s3_phA_chk_80 : checkRangeFast (s3_checkPhAAt) 626 6 = true := Eq.refl true
theorem s3_phA_chk_84 : checkRangeFast (s3_checkPhAAt) 640 4 = true := Eq.refl true
theorem s3_phBR_chk_0 : checkRangeFast (s3_checkPhBRAt) 0 36 = true := Eq.refl true
theorem s3_phBR_chk_4 : checkRangeFast (s3_checkPhBRAt) 134 36 = true := Eq.refl true
theorem s3_phBR_chk_8 : checkRangeFast (s3_checkPhBRAt) 268 36 = true := Eq.refl true
theorem s3_phBR_chk_12 : checkRangeFast (s3_checkPhBRAt) 401 37 = true := Eq.refl true
theorem s3_phBR_chk_16 : checkRangeFast (s3_checkPhBRAt) 537 36 = true := Eq.refl true
theorem s3_phBR_chk_20 : checkRangeFast (s3_checkPhBRAt) 671 33 = true := Eq.refl true
theorem s3_phBR_chk_24 : checkRangeFast (s3_checkPhBRAt) 800 35 = true := Eq.refl true
theorem s3_phBR_chk_28 : checkRangeFast (s3_checkPhBRAt) 929 35 = true := Eq.refl true
theorem s3_phBR_chk_32 : checkRangeFast (s3_checkPhBRAt) 1055 35 = true := Eq.refl true
theorem s3_phBR_chk_36 : checkRangeFast (s3_checkPhBRAt) 1184 37 = true := Eq.refl true
theorem s3_phBR0_chk_0 : checkRangeFast (s3_checkPhBR0At) 0 12 = true := Eq.refl true
theorem s3_initRun_chk_0 : checkRangeFast (s3_checkInitRunOne) 0 2 = true := Eq.refl true
theorem s3_initRun_chk_4 : checkRangeFast (s3_checkInitRunOne) 8 2 = true := Eq.refl true
theorem s3_initRun_chk_8 : checkRangeFast (s3_checkInitRunOne) 16 2 = true := Eq.refl true
theorem s3_initCor_chk_0 : checkRangeFast (s3_checkInitCornerOne) 0 1 = true := Eq.refl true
theorem s3_initCor_chk_4 : checkRangeFast (s3_checkInitCornerOne) 4 1 = true := Eq.refl true
theorem s3_initCor_chk_8 : checkRangeFast (s3_checkInitCornerOne) 8 1 = true := Eq.refl true
theorem s3_initCor_chk_12 : checkRangeFast (s3_checkInitCornerOne) 12 1 = true := Eq.refl true
theorem s3_initCor_chk_16 : checkRangeFast (s3_checkInitCornerOne) 16 1 = true := Eq.refl true
theorem s3_edge_chk_0 : checkRangeFast (s3_checkEdgeOne) 0 99 = true := Eq.refl true
theorem s3_edge_chk_4 : checkRangeFast (s3_checkEdgeOne) 311 51 = true := Eq.refl true
theorem s3_edge_chk_8 : checkRangeFast (s3_checkEdgeOne) 635 62 = true := Eq.refl true
theorem s3_edge_chk_12 : checkRangeFast (s3_checkEdgeOne) 978 31 = true := Eq.refl true
theorem s3_edge_chk_16 : checkRangeFast (s3_checkEdgeOne) 1279 50 = true := Eq.refl true
theorem s3_edge_chk_20 : checkRangeFast (s3_checkEdgeOne) 1573 49 = true := Eq.refl true
theorem s3_edge_chk_24 : checkRangeFast (s3_checkEdgeOne) 1913 69 = true := Eq.refl true
theorem s3_edge_chk_28 : checkRangeFast (s3_checkEdgeOne) 2249 97 = true := Eq.refl true
theorem s3_edge_chk_32 : checkRangeFast (s3_checkEdgeOne) 2613 71 = true := Eq.refl true
theorem s3_edge_chk_36 : checkRangeFast (s3_checkEdgeOne) 2897 95 = true := Eq.refl true
theorem s3_edge_chk_40 : checkRangeFast (s3_checkEdgeOne) 3277 95 = true := Eq.refl true
theorem s3_edge_chk_44 : checkRangeFast (s3_checkEdgeOne) 3657 95 = true := Eq.refl true
theorem s3_edge_chk_48 : checkRangeFast (s3_checkEdgeOne) 4024 93 = true := Eq.refl true
theorem s3_edge_chk_52 : checkRangeFast (s3_checkEdgeOne) 4348 93 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleS3
