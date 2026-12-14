module

public import Erdos1066.Lower19_72_CertRule_S3_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleS3

open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleFastV2

set_option maxRecDepth 200000

theorem s3_meta_chk_1 : checkRangeFast (s3_checkMetaOne) 374 374 = true := Eq.refl true
theorem s3_meta_chk_5 : checkRangeFast (s3_checkMetaOne) 1870 374 = true := Eq.refl true
theorem s3_meta_chk_9 : checkRangeFast (s3_checkMetaOne) 3366 373 = true := Eq.refl true
theorem s3_tgt_chk_1 : checkRangeFast (s3_checkTgtOne) 694 694 = true := Eq.refl true
theorem s3_tgt_chk_5 : checkRangeFast (s3_checkTgtOne) 3470 694 = true := Eq.refl true
theorem s3_outPool_chk_1 : checkRangeFast (s3_checkOutPoolOne) 237 236 = true := Eq.refl true
theorem s3_outPool_chk_5 : checkRangeFast (s3_checkOutPoolOne) 1181 236 = true := Eq.refl true
theorem s3_outPool_chk_9 : checkRangeFast (s3_checkOutPoolOne) 2125 236 = true := Eq.refl true
theorem s3_stbl_chk_1 : checkRangeFast (checkStepTblRow s3_stMap s3_rcps s3_stepTbl s3_Ns) 9 9 = true := Eq.refl true
theorem s3_stbl_chk_5 : checkRangeFast (checkStepTblRow s3_stMap s3_rcps s3_stepTbl s3_Ns) 45 8 = true := Eq.refl true
theorem s3_exttbl_chk_1 : checkRangeFast (s3_checkExtTblRow) 16 16 = true := Eq.refl true
theorem s3_exttbl_chk_5 : checkRangeFast (s3_checkExtTblRow) 80 16 = true := Eq.refl true
theorem s3_eo6tbl_chk_1 : checkRangeFast (s3_checkExtO6TblRow) 8 8 = true := Eq.refl true
theorem s3_m5tbl_chk_1 : checkRangeFast (s3_checkBrM5TblRow) 12 30 = true := Eq.refl true
theorem s3_m5tbl_chk_5 : checkRangeFast (s3_checkBrM5TblRow) 96 29 = true := Eq.refl true
theorem s3_m5tbl_chk_9 : checkRangeFast (s3_checkBrM5TblRow) 189 20 = true := Eq.refl true
theorem s3_m5tbl_chk_13 : checkRangeFast (s3_checkBrM5TblRow) 269 20 = true := Eq.refl true
theorem s3_m5tbl_chk_17 : checkRangeFast (s3_checkBrM5TblRow) 347 20 = true := Eq.refl true
theorem s3_m5tbl_chk_21 : checkRangeFast (s3_checkBrM5TblRow) 414 12 = true := Eq.refl true
theorem s3_m5tbl_chk_25 : checkRangeFast (s3_checkBrM5TblRow) 481 16 = true := Eq.refl true
theorem s3_m5tbl_chk_29 : checkRangeFast (s3_checkBrM5TblRow) 543 10 = true := Eq.refl true
theorem s3_m5tbl_chk_33 : checkRangeFast (s3_checkBrM5TblRow) 593 14 = true := Eq.refl true
theorem s3_phATbl_chk_1 : checkRangeFast (s3_checkPhATblRow) 10 10 = true := Eq.refl true
theorem s3_phATbl_chk_5 : checkRangeFast (s3_checkPhATblRow) 50 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_1 : checkRangeFast (s3_checkPhBRTblRow) 10 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_5 : checkRangeFast (s3_checkPhBRTblRow) 50 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_9 : checkRangeFast (s3_checkPhBRTblRow) 90 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_13 : checkRangeFast (s3_checkPhBRTblRow) 130 10 = true := Eq.refl true
theorem s3_vst_chk_1 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44 48 = true := Eq.refl true
theorem s3_vst_chk_5 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 293 41 = true := Eq.refl true
theorem s3_vst_chk_9 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 452 30 = true := Eq.refl true
theorem s3_vst_chk_13 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 606 42 = true := Eq.refl true
theorem s3_vst_chk_17 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 818 63 = true := Eq.refl true
theorem s3_vst_chk_21 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1085 41 = true := Eq.refl true
theorem s3_vst_chk_25 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1374 75 = true := Eq.refl true
theorem s3_vst_chk_29 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1645 116 = true := Eq.refl true
theorem s3_vst_chk_33 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1981 74 = true := Eq.refl true
theorem s3_vst_chk_37 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2236 64 = true := Eq.refl true
theorem s3_vst_chk_41 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2581 116 = true := Eq.refl true
theorem s3_vst_chk_45 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2997 59 = true := Eq.refl true
theorem s3_vst_chk_49 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3289 90 = true := Eq.refl true
theorem s3_vst_chk_53 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3613 111 = true := Eq.refl true
theorem s3_vst_chk_57 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 4057 115 = true := Eq.refl true
theorem s3_vst_chk_61 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 4809 86 = true := Eq.refl true
theorem s3_vst_chk_65 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5209 140 = true := Eq.refl true
theorem s3_vst_chk_69 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5727 60 = true := Eq.refl true
theorem s3_vst_chk_73 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5885 30 = true := Eq.refl true
theorem s3_vst_chk_77 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6024 70 = true := Eq.refl true
theorem s3_vst_chk_81 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6240 38 = true := Eq.refl true
theorem s3_vst_chk_85 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6373 44 = true := Eq.refl true
theorem s3_vst_chk_89 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6603 48 = true := Eq.refl true
theorem s3_vst_chk_93 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6804 56 = true := Eq.refl true
theorem s3_vst_chk_97 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6973 38 = true := Eq.refl true
theorem s3_vst_chk_101 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7158 41 = true := Eq.refl true
theorem s3_vst_chk_105 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7401 76 = true := Eq.refl true
theorem s3_vst_chk_109 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7626 74 = true := Eq.refl true
theorem s3_vst_chk_113 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7873 52 = true := Eq.refl true
theorem s3_vst_chk_117 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8058 67 = true := Eq.refl true
theorem s3_vst_chk_121 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8375 58 = true := Eq.refl true
theorem s3_vst_chk_125 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8601 34 = true := Eq.refl true
theorem s3_vst_chk_129 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8725 40 = true := Eq.refl true
theorem s3_vst_chk_133 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9005 88 = true := Eq.refl true
theorem s3_vst_chk_137 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9219 28 = true := Eq.refl true
theorem s3_vst_chk_141 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9438 34 = true := Eq.refl true
theorem s3_vst_chk_145 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9629 56 = true := Eq.refl true
theorem s3_vst_chk_149 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9866 66 = true := Eq.refl true
theorem s3_vst_chk_153 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10102 60 = true := Eq.refl true
theorem s3_vst_chk_157 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10365 80 = true := Eq.refl true
theorem s3_vst_chk_161 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10644 60 = true := Eq.refl true
theorem s3_vst_chk_165 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10939 76 = true := Eq.refl true
theorem s3_vst_chk_169 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11223 70 = true := Eq.refl true
theorem s3_vst_chk_173 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11523 85 = true := Eq.refl true
theorem s3_vst_chk_177 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11793 66 = true := Eq.refl true
theorem s3_vst_chk_181 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12074 60 = true := Eq.refl true
theorem s3_vst_chk_185 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12285 44 = true := Eq.refl true
theorem s3_vst_chk_189 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12519 42 = true := Eq.refl true
theorem s3_vst_chk_193 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12738 57 = true := Eq.refl true
theorem s3_vst_chk_197 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12973 54 = true := Eq.refl true
theorem s3_vst_chk_201 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13326 68 = true := Eq.refl true
theorem s3_vst_chk_205 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13566 53 = true := Eq.refl true
theorem s3_vst_chk_209 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13874 81 = true := Eq.refl true
theorem s3_vst_chk_213 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 14241 98 = true := Eq.refl true
theorem s3_vst_chk_217 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 14641 125 = true := Eq.refl true
theorem s3_vst_chk_221 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 15033 111 = true := Eq.refl true
theorem s3_vst_chk_225 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 15493 80 = true := Eq.refl true
theorem s3_vst_chk_229 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 15810 152 = true := Eq.refl true
theorem s3_vst_chk_233 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 16537 143 = true := Eq.refl true
theorem s3_vst_chk_237 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 16932 129 = true := Eq.refl true
theorem s3_vst_chk_241 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 17302 133 = true := Eq.refl true
theorem s3_vst_chk_245 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 17754 88 = true := Eq.refl true
theorem s3_vst_chk_249 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 18436 93 = true := Eq.refl true
theorem s3_vst_chk_253 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 18893 120 = true := Eq.refl true
theorem s3_vst_chk_257 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19326 99 = true := Eq.refl true
theorem s3_vst_chk_261 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19703 77 = true := Eq.refl true
theorem s3_vst_chk_265 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20065 65 = true := Eq.refl true
theorem s3_vst_chk_269 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20403 83 = true := Eq.refl true
theorem s3_vst_chk_273 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20755 57 = true := Eq.refl true
theorem s3_vst_chk_277 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 21017 83 = true := Eq.refl true
theorem s3_vst_chk_281 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 21336 135 = true := Eq.refl true
theorem s3_vst_chk_285 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 21801 116 = true := Eq.refl true
theorem s3_vst_chk_289 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 22291 115 = true := Eq.refl true
theorem s3_vst_chk_293 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 22922 133 = true := Eq.refl true
theorem s3_vst_chk_297 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 23480 71 = true := Eq.refl true
theorem s3_vst_chk_301 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 23777 115 = true := Eq.refl true
theorem s3_vst_chk_305 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24132 96 = true := Eq.refl true
theorem s3_vst_chk_309 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24407 147 = true := Eq.refl true
theorem s3_vst_chk_313 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24862 62 = true := Eq.refl true
theorem s3_vst_chk_317 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25101 41 = true := Eq.refl true
theorem s3_vst_chk_321 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25439 41 = true := Eq.refl true
theorem s3_vst_chk_325 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25705 72 = true := Eq.refl true
theorem s3_vst_chk_329 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26005 68 = true := Eq.refl true
theorem s3_vst_chk_333 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26371 106 = true := Eq.refl true
theorem s3_vst_chk_337 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26776 103 = true := Eq.refl true
theorem s3_vst_chk_341 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27142 51 = true := Eq.refl true
theorem s3_vst_chk_345 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27403 67 = true := Eq.refl true
theorem s3_vst_chk_349 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27667 56 = true := Eq.refl true
theorem s3_vst_chk_353 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28040 68 = true := Eq.refl true
theorem s3_vst_chk_357 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28407 96 = true := Eq.refl true
theorem s3_vst_chk_361 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28733 101 = true := Eq.refl true
theorem s3_vst_chk_365 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 29155 126 = true := Eq.refl true
theorem s3_vst_chk_369 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 29623 123 = true := Eq.refl true
theorem s3_vst_chk_373 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 30132 121 = true := Eq.refl true
theorem s3_vst_chk_377 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 30561 264 = true := Eq.refl true
theorem s3_vst_chk_381 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 31246 116 = true := Eq.refl true
theorem s3_vst_chk_385 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 31668 108 = true := Eq.refl true
theorem s3_vst_chk_389 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32304 163 = true := Eq.refl true
theorem s3_vst_chk_393 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32697 56 = true := Eq.refl true
theorem s3_vst_chk_397 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32933 45 = true := Eq.refl true
theorem s3_vst_chk_401 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33232 81 = true := Eq.refl true
theorem s3_vst_chk_405 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33541 68 = true := Eq.refl true
theorem s3_vst_chk_409 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33915 60 = true := Eq.refl true
theorem s3_vst_chk_413 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34231 49 = true := Eq.refl true
theorem s3_vst_chk_417 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34568 88 = true := Eq.refl true
theorem s3_vst_chk_421 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34857 195 = true := Eq.refl true
theorem s3_vst_chk_425 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35348 81 = true := Eq.refl true
theorem s3_vst_chk_429 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35693 74 = true := Eq.refl true
theorem s3_vst_chk_433 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 36066 95 = true := Eq.refl true
theorem s3_vst_chk_437 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 36426 108 = true := Eq.refl true
theorem s3_vst_chk_441 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 36901 111 = true := Eq.refl true
theorem s3_vst_chk_445 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37349 73 = true := Eq.refl true
theorem s3_vst_chk_449 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37667 63 = true := Eq.refl true
theorem s3_vst_chk_453 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37978 85 = true := Eq.refl true
theorem s3_vst_chk_457 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 38479 110 = true := Eq.refl true
theorem s3_vst_chk_461 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 38873 119 = true := Eq.refl true
theorem s3_vst_chk_465 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 39349 136 = true := Eq.refl true
theorem s3_vst_chk_469 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 39852 137 = true := Eq.refl true
theorem s3_vst_chk_473 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 40327 92 = true := Eq.refl true
theorem s3_vst_chk_477 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 40781 299 = true := Eq.refl true
theorem s3_vst_chk_481 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 41521 133 = true := Eq.refl true
theorem s3_vst_chk_485 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 41999 130 = true := Eq.refl true
theorem s3_vst_chk_489 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 42683 122 = true := Eq.refl true
theorem s3_vst_chk_493 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 43306 106 = true := Eq.refl true
theorem s3_vst_chk_497 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 43681 89 = true := Eq.refl true
theorem s3_vst_chk_501 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44069 82 = true := Eq.refl true
theorem s3_vst_chk_505 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44482 88 = true := Eq.refl true
theorem s3_vst_chk_509 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44892 81 = true := Eq.refl true
theorem s3_vst_chk_513 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 45354 83 = true := Eq.refl true
theorem s3_vst_chk_517 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 45687 105 = true := Eq.refl true
theorem s3_vst_chk_521 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 46053 170 = true := Eq.refl true
theorem s3_vst_chk_525 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 46550 124 = true := Eq.refl true
theorem s3_vst_chk_529 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 47088 134 = true := Eq.refl true
theorem s3_vst_chk_533 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 47641 104 = true := Eq.refl true
theorem s3_vst_chk_537 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 48237 129 = true := Eq.refl true
theorem s3_vst_chk_541 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 48836 100 = true := Eq.refl true
theorem s3_vst_chk_545 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49214 85 = true := Eq.refl true
theorem s3_vst_chk_549 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49612 81 = true := Eq.refl true
theorem s3_vst_chk_553 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49977 124 = true := Eq.refl true
theorem s3_vst_chk_557 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 50385 89 = true := Eq.refl true
theorem s3_vst_chk_561 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 50768 93 = true := Eq.refl true
theorem s3_vst_chk_565 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 51220 135 = true := Eq.refl true
theorem s3_vst_chk_569 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 51735 138 = true := Eq.refl true
theorem s3_vst_chk_573 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 52276 216 = true := Eq.refl true
theorem s3_vst_chk_577 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 52854 108 = true := Eq.refl true
theorem s3_vst_chk_581 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 53273 82 = true := Eq.refl true
theorem s3_vst_chk_585 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 53693 93 = true := Eq.refl true
theorem s3_vst_chk_589 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54126 74 = true := Eq.refl true
theorem s3_vst_chk_593 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54434 80 = true := Eq.refl true
theorem s3_vst_chk_597 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54854 82 = true := Eq.refl true
theorem s3_vst_chk_601 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 55193 105 = true := Eq.refl true
theorem s3_vst_chk_605 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 55619 134 = true := Eq.refl true
theorem s3_vst_chk_609 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56047 158 = true := Eq.refl true
theorem s3_vst_chk_613 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56520 80 = true := Eq.refl true
theorem s3_vst_chk_617 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56862 59 = true := Eq.refl true
theorem s3_vst_chk_621 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 57201 82 = true := Eq.refl true
theorem s3_vst_chk_625 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 57555 177 = true := Eq.refl true
theorem s3_vst_chk_629 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 58071 64 = true := Eq.refl true
theorem s3_vst_chk_633 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 58448 107 = true := Eq.refl true
theorem s3_vst_chk_637 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 58916 120 = true := Eq.refl true
theorem s3_vst_chk_641 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 59405 119 = true := Eq.refl true
theorem s3_vst_chk_645 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 59923 124 = true := Eq.refl true
theorem s3_vst_chk_649 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 60612 169 = true := Eq.refl true
theorem s3_vst_chk_653 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 61220 99 = true := Eq.refl true
theorem s3_vst_chk_657 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 61696 107 = true := Eq.refl true
theorem s3_vst_chk_661 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 62412 117 = true := Eq.refl true
theorem s3_vst_chk_665 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 62798 111 = true := Eq.refl true
theorem s3_vst_chk_669 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63215 93 = true := Eq.refl true
theorem s3_vst_chk_673 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63603 88 = true := Eq.refl true
theorem s3_vst_chk_677 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63996 118 = true := Eq.refl true
theorem s3_vst_chk_681 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 64461 85 = true := Eq.refl true
theorem s3_vst_chk_685 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 64822 94 = true := Eq.refl true
theorem s3_vst_chk_689 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 65187 102 = true := Eq.refl true
theorem s3_vst_chk_693 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 65667 124 = true := Eq.refl true
theorem s3_vst_chk_697 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 66177 125 = true := Eq.refl true
theorem s3_vst_chk_701 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 66699 126 = true := Eq.refl true
theorem s3_vst_chk_705 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 67261 131 = true := Eq.refl true
theorem s3_vst_chk_709 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 67742 318 = true := Eq.refl true
theorem s3_vst_chk_713 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 68498 111 = true := Eq.refl true
theorem s3_vst_chk_717 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 68988 300 = true := Eq.refl true
theorem s3_vst_chk_721 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 69744 122 = true := Eq.refl true
theorem s3_vst_chk_725 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 70174 119 = true := Eq.refl true
theorem s3_pe_chk_1 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 123 57 = true := Eq.refl true
theorem s3_pe_chk_5 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 414 64 = true := Eq.refl true
theorem s3_pe_chk_9 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 618 46 = true := Eq.refl true
theorem s3_pe_chk_13 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 812 54 = true := Eq.refl true
theorem s3_pe_chk_17 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1076 123 = true := Eq.refl true
theorem s3_pe_chk_21 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1325 42 = true := Eq.refl true
theorem s3_pe_chk_25 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1624 117 = true := Eq.refl true
theorem s3_pe_chk_29 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1915 43 = true := Eq.refl true
theorem s3_pe_chk_33 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2215 64 = true := Eq.refl true
theorem s3_pe_chk_37 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2449 57 = true := Eq.refl true
theorem s3_pe_chk_41 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2724 32 = true := Eq.refl true
theorem s3_pe_chk_45 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2848 46 = true := Eq.refl true
theorem s3_pe_chk_49 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3003 30 = true := Eq.refl true
theorem s3_pe_chk_53 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3158 39 = true := Eq.refl true
theorem s3_pe_chk_57 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3320 31 = true := Eq.refl true
theorem s3_pe_chk_61 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3482 34 = true := Eq.refl true
theorem s3_pe_chk_65 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3692 95 = true := Eq.refl true
theorem s3_pe_chk_69 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3905 20 = true := Eq.refl true
theorem s3_pe_chk_73 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4044 38 = true := Eq.refl true
theorem s3_pe_chk_77 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4209 43 = true := Eq.refl true
theorem s3_pe_chk_81 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4411 80 = true := Eq.refl true
theorem s3_pe_chk_85 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4813 68 = true := Eq.refl true
theorem s3_pe_chk_89 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5084 85 = true := Eq.refl true
theorem s3_pe_chk_93 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5447 13 = true := Eq.refl true
theorem s3_pe_chk_97 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5534 37 = true := Eq.refl true
theorem s3_pe_chk_101 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5624 32 = true := Eq.refl true
theorem s3_pe_chk_105 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5881 53 = true := Eq.refl true
theorem s3_pe_chk_109 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6162 52 = true := Eq.refl true
theorem s3_pe_chk_113 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6328 45 = true := Eq.refl true
theorem s3_pe_chk_117 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6508 89 = true := Eq.refl true
theorem s3_pe_chk_121 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6721 98 = true := Eq.refl true
theorem s3_pe_chk_125 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6910 40 = true := Eq.refl true
theorem s3_pe_chk_129 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7054 58 = true := Eq.refl true
theorem s3_pe_chk_133 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7382 106 = true := Eq.refl true
theorem s3_pe_chk_137 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7738 110 = true := Eq.refl true
theorem s3_pe_chk_141 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8015 31 = true := Eq.refl true
theorem s3_pe_chk_145 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8143 48 = true := Eq.refl true
theorem s3_pe_chk_149 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8340 93 = true := Eq.refl true
theorem s3_pe_chk_153 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8596 74 = true := Eq.refl true
theorem s3_pe_chk_157 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8853 88 = true := Eq.refl true
theorem s3_pe_chk_161 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9084 48 = true := Eq.refl true
theorem s3_pe_chk_165 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9251 35 = true := Eq.refl true
theorem s3_pe_chk_169 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9441 35 = true := Eq.refl true
theorem s3_pe_chk_173 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9684 37 = true := Eq.refl true
theorem s3_pe_chk_177 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9809 37 = true := Eq.refl true
theorem s3_pe_chk_181 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9924 28 = true := Eq.refl true
theorem s3_pe_chk_185 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10138 34 = true := Eq.refl true
theorem s3_pe_chk_189 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10337 41 = true := Eq.refl true
theorem s3_pe_chk_193 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10693 90 = true := Eq.refl true
theorem s3_pe_chk_197 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11024 111 = true := Eq.refl true
theorem s3_pe_chk_201 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11296 88 = true := Eq.refl true
theorem s3_pe_chk_205 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11469 21 = true := Eq.refl true
theorem s3_pe_chk_209 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11603 141 = true := Eq.refl true
theorem s3_pe_chk_213 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11917 49 = true := Eq.refl true
theorem s3_pe_chk_217 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12234 48 = true := Eq.refl true
theorem s3_pe_chk_221 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12404 36 = true := Eq.refl true
theorem s3_pe_chk_225 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12596 43 = true := Eq.refl true
theorem s3_pe_chk_229 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12802 97 = true := Eq.refl true
theorem s3_pe_chk_233 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13037 69 = true := Eq.refl true
theorem s3_pe_chk_237 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13318 31 = true := Eq.refl true
theorem s3_pe_chk_241 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13476 34 = true := Eq.refl true
theorem s3_pe_chk_245 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13666 60 = true := Eq.refl true
theorem s3_pe_chk_249 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14020 101 = true := Eq.refl true
theorem s3_pe_chk_253 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14408 49 = true := Eq.refl true
theorem s3_pe_chk_257 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14746 38 = true := Eq.refl true
theorem s3_pe_chk_261 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14868 40 = true := Eq.refl true
theorem s3_pe_chk_265 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15024 103 = true := Eq.refl true
theorem s3_pe_chk_269 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15448 69 = true := Eq.refl true
theorem s3_pe_chk_273 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15723 39 = true := Eq.refl true
theorem s3_pe_chk_277 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15890 43 = true := Eq.refl true
theorem s3_pe_chk_281 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16091 62 = true := Eq.refl true
theorem s3_pe_chk_285 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16395 36 = true := Eq.refl true
theorem s3_pe_chk_289 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16558 24 = true := Eq.refl true
theorem s3_pe_chk_293 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16786 62 = true := Eq.refl true
theorem s3_pe_chk_297 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17132 101 = true := Eq.refl true
theorem s3_pe_chk_301 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17486 85 = true := Eq.refl true
theorem s3_pe_chk_305 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17759 36 = true := Eq.refl true
theorem s3_pe_chk_309 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17968 72 = true := Eq.refl true
theorem s3_pe_chk_313 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18254 52 = true := Eq.refl true
theorem s3_pe_chk_317 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18426 42 = true := Eq.refl true
theorem s3_pe_chk_321 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18617 43 = true := Eq.refl true
theorem s3_pe_chk_325 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18866 46 = true := Eq.refl true
theorem s3_pe_chk_329 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19047 53 = true := Eq.refl true
theorem s3_pe_chk_333 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19346 96 = true := Eq.refl true
theorem s3_pe_chk_337 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19700 51 = true := Eq.refl true
theorem s3_pe_chk_341 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20012 34 = true := Eq.refl true
theorem s3_pe_chk_345 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20159 110 = true := Eq.refl true
theorem s3_pe_chk_349 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20531 60 = true := Eq.refl true
theorem s3_pe_chk_353 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20802 53 = true := Eq.refl true
theorem s3_pe_chk_357 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21027 76 = true := Eq.refl true
theorem s3_pe_chk_361 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21186 25 = true := Eq.refl true
theorem s3_pe_chk_365 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21297 26 = true := Eq.refl true
theorem s3_pe_chk_369 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21438 31 = true := Eq.refl true
theorem s3_pe_chk_373 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21577 30 = true := Eq.refl true
theorem s3_pe_chk_377 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21858 34 = true := Eq.refl true
theorem s3_pe_chk_381 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21946 31 = true := Eq.refl true
theorem s3_pe_chk_385 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22053 26 = true := Eq.refl true
theorem s3_pe_chk_389 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22133 34 = true := Eq.refl true
theorem s3_pe_chk_393 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22326 29 = true := Eq.refl true
theorem s3_pe_chk_397 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22502 49 = true := Eq.refl true
theorem s3_pe_chk_401 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22807 60 = true := Eq.refl true
theorem s3_pe_chk_405 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23052 72 = true := Eq.refl true
theorem s3_pe_chk_409 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23257 67 = true := Eq.refl true
theorem s3_pe_chk_413 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23528 7 = true := Eq.refl true
theorem s3_pe_chk_417 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23584 14 = true := Eq.refl true
theorem s3_pe_chk_421 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23641 14 = true := Eq.refl true
theorem s3_pe_chk_425 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23725 30 = true := Eq.refl true
theorem s3_pe_chk_429 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24018 44 = true := Eq.refl true
theorem s3_pe_chk_433 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24283 45 = true := Eq.refl true
theorem s3_pe_chk_437 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24466 37 = true := Eq.refl true
theorem s3_pe_chk_441 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24625 54 = true := Eq.refl true
theorem s3_pe_chk_445 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24796 85 = true := Eq.refl true
theorem s3_pe_chk_449 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25092 32 = true := Eq.refl true
theorem s3_pe_chk_453 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25228 28 = true := Eq.refl true
theorem s3_pe_chk_457 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25383 44 = true := Eq.refl true
theorem s3_pe_chk_461 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25592 47 = true := Eq.refl true
theorem s3_pe_chk_465 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25925 86 = true := Eq.refl true
theorem s3_pe_chk_469 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26254 79 = true := Eq.refl true
theorem s3_pe_chk_473 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26561 75 = true := Eq.refl true
theorem s3_pe_chk_477 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26704 27 = true := Eq.refl true
theorem s3_pe_chk_481 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26800 21 = true := Eq.refl true
theorem s3_pe_chk_485 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 27019 46 = true := Eq.refl true
theorem s3_pe_chk_489 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 27306 24 = true := Eq.refl true
theorem s3_node_chk_1 : checkRangeFast (s3_checkNodeAll) 396 411 = true := Eq.refl true
theorem s3_node_chk_5 : checkRangeFast (s3_checkNodeAll) 1965 337 = true := Eq.refl true
theorem s3_node_chk_9 : checkRangeFast (s3_checkNodeAll) 3484 425 = true := Eq.refl true
theorem s3_node_chk_13 : checkRangeFast (s3_checkNodeAll) 5165 421 = true := Eq.refl true
theorem s3_node_chk_17 : checkRangeFast (s3_checkNodeAll) 6750 345 = true := Eq.refl true
theorem s3_node_chk_21 : checkRangeFast (s3_checkNodeAll) 8250 429 = true := Eq.refl true
theorem s3_node_chk_25 : checkRangeFast (s3_checkNodeAll) 9940 424 = true := Eq.refl true
theorem s3_node_chk_29 : checkRangeFast (s3_checkNodeAll) 11542 344 = true := Eq.refl true
theorem s3_node_chk_33 : checkRangeFast (s3_checkNodeAll) 13016 435 = true := Eq.refl true
theorem s3_node_chk_37 : checkRangeFast (s3_checkNodeAll) 14719 410 = true := Eq.refl true
theorem s3_node_chk_41 : checkRangeFast (s3_checkNodeAll) 16326 337 = true := Eq.refl true
theorem s3_node_chk_45 : checkRangeFast (s3_checkNodeAll) 17787 431 = true := Eq.refl true
theorem s3_node_chk_49 : checkRangeFast (s3_checkNodeAll) 19498 401 = true := Eq.refl true
theorem s3_node_chk_53 : checkRangeFast (s3_checkNodeAll) 21099 353 = true := Eq.refl true
theorem s3_node_chk_57 : checkRangeFast (s3_checkNodeAll) 22557 426 = true := Eq.refl true
theorem s3_node_chk_61 : checkRangeFast (s3_checkNodeAll) 24273 397 = true := Eq.refl true
theorem s3_node_chk_65 : checkRangeFast (s3_checkNodeAll) 25873 368 = true := Eq.refl true
theorem s3_node_chk_69 : checkRangeFast (s3_checkNodeAll) 27330 424 = true := Eq.refl true
theorem s3_node_chk_73 : checkRangeFast (s3_checkNodeAll) 29038 398 = true := Eq.refl true
theorem s3_node_chk_77 : checkRangeFast (s3_checkNodeAll) 30646 379 = true := Eq.refl true
theorem s3_node_chk_81 : checkRangeFast (s3_checkNodeAll) 32125 391 = true := Eq.refl true
theorem s3_node_chk_85 : checkRangeFast (s3_checkNodeAll) 33805 404 = true := Eq.refl true
theorem s3_node_chk_89 : checkRangeFast (s3_checkNodeAll) 35421 396 = true := Eq.refl true
theorem s3_node_chk_93 : checkRangeFast (s3_checkNodeAll) 36899 387 = true := Eq.refl true
theorem s3_node_chk_97 : checkRangeFast (s3_checkNodeAll) 38572 416 = true := Eq.refl true
theorem s3_node_chk_101 : checkRangeFast (s3_checkNodeAll) 40193 399 = true := Eq.refl true
theorem s3_node_chk_105 : checkRangeFast (s3_checkNodeAll) 41663 388 = true := Eq.refl true
theorem s3_node_chk_109 : checkRangeFast (s3_checkNodeAll) 43338 426 = true := Eq.refl true
theorem s3_node_chk_113 : checkRangeFast (s3_checkNodeAll) 44963 400 = true := Eq.refl true
theorem s3_node_chk_117 : checkRangeFast (s3_checkNodeAll) 46432 389 = true := Eq.refl true
theorem s3_node_chk_121 : checkRangeFast (s3_checkNodeAll) 48103 429 = true := Eq.refl true
theorem s3_node_chk_125 : checkRangeFast (s3_checkNodeAll) 49736 396 = true := Eq.refl true
theorem s3_node_chk_129 : checkRangeFast (s3_checkNodeAll) 51203 392 = true := Eq.refl true
theorem s3_node_chk_133 : checkRangeFast (s3_checkNodeAll) 52864 429 = true := Eq.refl true
theorem s3_node_chk_137 : checkRangeFast (s3_checkNodeAll) 54505 401 = true := Eq.refl true
theorem s3_node_chk_141 : checkRangeFast (s3_checkNodeAll) 55965 413 = true := Eq.refl true
theorem s3_node_chk_145 : checkRangeFast (s3_checkNodeAll) 57630 425 = true := Eq.refl true
theorem s3_node_chk_149 : checkRangeFast (s3_checkNodeAll) 59271 399 = true := Eq.refl true
theorem s3_node_chk_153 : checkRangeFast (s3_checkNodeAll) 60733 405 = true := Eq.refl true
theorem s3_node_chk_157 : checkRangeFast (s3_checkNodeAll) 62389 428 = true := Eq.refl true
theorem s3_node_chk_161 : checkRangeFast (s3_checkNodeAll) 64046 391 = true := Eq.refl true
theorem s3_node_chk_165 : checkRangeFast (s3_checkNodeAll) 65520 384 = true := Eq.refl true
theorem s3_node_chk_169 : checkRangeFast (s3_checkNodeAll) 67149 426 = true := Eq.refl true
theorem s3_node_chk_173 : checkRangeFast (s3_checkNodeAll) 68811 393 = true := Eq.refl true
theorem s3_node_chk_177 : checkRangeFast (s3_checkNodeAll) 70307 369 = true := Eq.refl true
theorem s3_node_chk_181 : checkRangeFast (s3_checkNodeAll) 71906 427 = true := Eq.refl true
theorem s3_node_chk_185 : checkRangeFast (s3_checkNodeAll) 73580 389 = true := Eq.refl true
theorem s3_node_chk_189 : checkRangeFast (s3_checkNodeAll) 75089 351 = true := Eq.refl true
theorem s3_node_chk_193 : checkRangeFast (s3_checkNodeAll) 76667 427 = true := Eq.refl true
theorem s3_node_chk_197 : checkRangeFast (s3_checkNodeAll) 78345 394 = true := Eq.refl true
theorem s3_node_chk_201 : checkRangeFast (s3_checkNodeAll) 79863 320 = true := Eq.refl true
theorem s3_node_chk_205 : checkRangeFast (s3_checkNodeAll) 81420 427 = true := Eq.refl true
theorem s3_node_chk_209 : checkRangeFast (s3_checkNodeAll) 83094 406 = true := Eq.refl true
theorem s3_node_chk_213 : checkRangeFast (s3_checkNodeAll) 84631 335 = true := Eq.refl true
theorem s3_node_chk_217 : checkRangeFast (s3_checkNodeAll) 86162 431 = true := Eq.refl true
theorem s3_vext_chk_1 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 863 980 = true := Eq.refl true
theorem s3_vext_chk_5 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 4736 998 = true := Eq.refl true
theorem s3_vext_chk_9 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 7382 743 = true := Eq.refl true
theorem s3_vext_chk_13 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 10796 968 = true := Eq.refl true
theorem s3_vext_chk_17 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 13883 641 = true := Eq.refl true
theorem s3_vext_chk_21 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 17408 997 = true := Eq.refl true
theorem s3_vext_chk_25 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 21085 781 = true := Eq.refl true
theorem s3_vext_chk_29 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 24265 581 = true := Eq.refl true
theorem s3_vext_chk_33 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 27685 867 = true := Eq.refl true
theorem s3_vext_chk_37 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 30402 997 = true := Eq.refl true
theorem s3_vext_chk_41 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 33800 877 = true := Eq.refl true
theorem s3_vext_chk_45 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 37509 955 = true := Eq.refl true
theorem s3_vext_chk_49 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 40905 996 = true := Eq.refl true
theorem s3_vext_chk_53 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 44623 949 = true := Eq.refl true
theorem s3_vext_chk_57 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 47920 970 = true := Eq.refl true
theorem s3_vext_chk_61 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 51312 599 = true := Eq.refl true
theorem s3_vext_chk_65 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 54408 983 = true := Eq.refl true
theorem s3_vext_chk_69 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 58206 636 = true := Eq.refl true
theorem s3_vext_chk_73 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 61476 997 = true := Eq.refl true
theorem s3_vext_chk_77 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 65450 928 = true := Eq.refl true
theorem s3_vext_chk_81 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 69297 996 = true := Eq.refl true
theorem s3_eo6_chk_1 : checkRangeFast (s3_checkExtO6At) 96 78 = true := Eq.refl true
theorem s3_eo6_chk_5 : checkRangeFast (s3_checkExtO6At) 338 81 = true := Eq.refl true
theorem s3_eo6_chk_9 : checkRangeFast (s3_checkExtO6At) 553 81 = true := Eq.refl true
theorem s3_eo6_chk_13 : checkRangeFast (s3_checkExtO6At) 764 53 = true := Eq.refl true
theorem s3_eo6_chk_17 : checkRangeFast (s3_checkExtO6At) 978 35 = true := Eq.refl true
theorem s3_eo6_chk_21 : checkRangeFast (s3_checkExtO6At) 1189 68 = true := Eq.refl true
theorem s3_eo6_chk_25 : checkRangeFast (s3_checkExtO6At) 1380 63 = true := Eq.refl true
theorem s3_eo6_chk_29 : checkRangeFast (s3_checkExtO6At) 1575 38 = true := Eq.refl true
theorem s3_eo6_chk_33 : checkRangeFast (s3_checkExtO6At) 1744 57 = true := Eq.refl true
theorem s3_eo6_chk_37 : checkRangeFast (s3_checkExtO6At) 1904 37 = true := Eq.refl true
theorem s3_eo6_chk_41 : checkRangeFast (s3_checkExtO6At) 2060 12 = true := Eq.refl true
theorem s3_eo6_chk_45 : checkRangeFast (s3_checkExtO6At) 2185 20 = true := Eq.refl true
theorem s3_eo6_chk_49 : checkRangeFast (s3_checkExtO6At) 2308 27 = true := Eq.refl true
theorem s3_eo6_chk_53 : checkRangeFast (s3_checkExtO6At) 2403 20 = true := Eq.refl true
theorem s3_eo6_chk_57 : checkRangeFast (s3_checkExtO6At) 2517 40 = true := Eq.refl true
theorem s3_eo6_chk_61 : checkRangeFast (s3_checkExtO6At) 2659 45 = true := Eq.refl true
theorem s3_eo6_chk_65 : checkRangeFast (s3_checkExtO6At) 2783 55 = true := Eq.refl true
theorem s3_eo6_chk_69 : checkRangeFast (s3_checkExtO6At) 2916 32 = true := Eq.refl true
theorem s3_eo6_chk_73 : checkRangeFast (s3_checkExtO6At) 3043 13 = true := Eq.refl true
theorem s3_eo6_chk_77 : checkRangeFast (s3_checkExtO6At) 3146 27 = true := Eq.refl true
theorem s3_eo6_chk_81 : checkRangeFast (s3_checkExtO6At) 3259 13 = true := Eq.refl true
theorem s3_eo6_chk_85 : checkRangeFast (s3_checkExtO6At) 3342 21 = true := Eq.refl true
theorem s3_eo6_chk_89 : checkRangeFast (s3_checkExtO6At) 3480 25 = true := Eq.refl true
theorem s3_eo6_chk_93 : checkRangeFast (s3_checkExtO6At) 3579 56 = true := Eq.refl true
theorem s3_eo6_chk_97 : checkRangeFast (s3_checkExtO6At) 3734 16 = true := Eq.refl true
theorem s3_eo6_chk_101 : checkRangeFast (s3_checkExtO6At) 3832 52 = true := Eq.refl true
theorem s3_eo6_chk_105 : checkRangeFast (s3_checkExtO6At) 3960 10 = true := Eq.refl true
theorem s3_eo6_chk_109 : checkRangeFast (s3_checkExtO6At) 4026 28 = true := Eq.refl true
theorem s3_m5_chk_1 : checkRangeFast (s3_checkMid5At) 39 40 = true := Eq.refl true
theorem s3_m5_chk_5 : checkRangeFast (s3_checkMid5At) 182 39 = true := Eq.refl true
theorem s3_m5_chk_9 : checkRangeFast (s3_checkMid5At) 319 36 = true := Eq.refl true
theorem s3_m5_chk_13 : checkRangeFast (s3_checkMid5At) 456 36 = true := Eq.refl true
theorem s3_m5_chk_17 : checkRangeFast (s3_checkMid5At) 596 39 = true := Eq.refl true
theorem s3_m5_chk_21 : checkRangeFast (s3_checkMid5At) 739 34 = true := Eq.refl true
theorem s3_m5_chk_25 : checkRangeFast (s3_checkMid5At) 876 35 = true := Eq.refl true
theorem s3_m5_chk_29 : checkRangeFast (s3_checkMid5At) 1019 39 = true := Eq.refl true
theorem s3_m5_chk_33 : checkRangeFast (s3_checkMid5At) 1157 33 = true := Eq.refl true
theorem s3_m5_chk_37 : checkRangeFast (s3_checkMid5At) 1295 40 = true := Eq.refl true
theorem s3_m5_chk_41 : checkRangeFast (s3_checkMid5At) 1386 10 = true := Eq.refl true
theorem s3_m5_chk_45 : checkRangeFast (s3_checkMid5At) 1425 11 = true := Eq.refl true
theorem s3_m5_chk_49 : checkRangeFast (s3_checkMid5At) 1458 7 = true := Eq.refl true
theorem s3_m5_chk_53 : checkRangeFast (s3_checkMid5At) 1496 10 = true := Eq.refl true
theorem s3_m5_chk_57 : checkRangeFast (s3_checkMid5At) 1534 9 = true := Eq.refl true
theorem s3_m5_chk_61 : checkRangeFast (s3_checkMid5At) 1573 10 = true := Eq.refl true
theorem s3_m5_chk_65 : checkRangeFast (s3_checkMid5At) 1612 4 = true := Eq.refl true
theorem s3_m5_chk_69 : checkRangeFast (s3_checkMid5At) 1644 11 = true := Eq.refl true
theorem s3_m5_chk_73 : checkRangeFast (s3_checkMid5At) 1681 9 = true := Eq.refl true
theorem s3_m5_chk_77 : checkRangeFast (s3_checkMid5At) 1722 8 = true := Eq.refl true
theorem s3_m5_chk_81 : checkRangeFast (s3_checkMid5At) 1762 11 = true := Eq.refl true
theorem s3_m5_chk_85 : checkRangeFast (s3_checkMid5At) 1791 12 = true := Eq.refl true
theorem s3_m5_chk_89 : checkRangeFast (s3_checkMid5At) 1832 10 = true := Eq.refl true
theorem s3_m5_chk_93 : checkRangeFast (s3_checkMid5At) 1869 11 = true := Eq.refl true
theorem s3_m5_chk_97 : checkRangeFast (s3_checkMid5At) 1909 11 = true := Eq.refl true
theorem s3_m5_chk_101 : checkRangeFast (s3_checkMid5At) 1942 8 = true := Eq.refl true
theorem s3_m5_chk_105 : checkRangeFast (s3_checkMid5At) 1981 10 = true := Eq.refl true
theorem s3_m5_chk_109 : checkRangeFast (s3_checkMid5At) 2016 11 = true := Eq.refl true
theorem s3_m5_chk_113 : checkRangeFast (s3_checkMid5At) 2056 10 = true := Eq.refl true
theorem s3_m5_chk_117 : checkRangeFast (s3_checkMid5At) 2099 4 = true := Eq.refl true
theorem s3_m5_chk_121 : checkRangeFast (s3_checkMid5At) 2129 10 = true := Eq.refl true
theorem s3_m5_chk_125 : checkRangeFast (s3_checkMid5At) 2168 6 = true := Eq.refl true
theorem s3_m5_chk_129 : checkRangeFast (s3_checkMid5At) 2205 10 = true := Eq.refl true
theorem s3_m5_chk_133 : checkRangeFast (s3_checkMid5At) 2242 11 = true := Eq.refl true
theorem s3_m5_chk_137 : checkRangeFast (s3_checkMid5At) 2273 7 = true := Eq.refl true
theorem s3_m5_chk_141 : checkRangeFast (s3_checkMid5At) 2310 10 = true := Eq.refl true
theorem s3_m5_chk_145 : checkRangeFast (s3_checkMid5At) 2349 8 = true := Eq.refl true
theorem s3_m5_chk_149 : checkRangeFast (s3_checkMid5At) 2385 10 = true := Eq.refl true
theorem s3_m5_chk_153 : checkRangeFast (s3_checkMid5At) 2425 4 = true := Eq.refl true
theorem s3_m5_chk_157 : checkRangeFast (s3_checkMid5At) 2455 10 = true := Eq.refl true
theorem s3_m5_chk_161 : checkRangeFast (s3_checkMid5At) 2493 4 = true := Eq.refl true
theorem s3_m5_chk_165 : checkRangeFast (s3_checkMid5At) 2526 10 = true := Eq.refl true
theorem s3_m5_chk_169 : checkRangeFast (s3_checkMid5At) 2565 10 = true := Eq.refl true
theorem s3_m5_chk_173 : checkRangeFast (s3_checkMid5At) 2595 8 = true := Eq.refl true
theorem s3_m5_chk_177 : checkRangeFast (s3_checkMid5At) 2633 10 = true := Eq.refl true
theorem s3_m5_chk_181 : checkRangeFast (s3_checkMid5At) 2667 11 = true := Eq.refl true
theorem s3_m5_chk_185 : checkRangeFast (s3_checkMid5At) 2706 9 = true := Eq.refl true
theorem s3_m5_chk_189 : checkRangeFast (s3_checkMid5At) 2746 7 = true := Eq.refl true
theorem s3_m5_chk_193 : checkRangeFast (s3_checkMid5At) 2774 11 = true := Eq.refl true
theorem s3_m5_chk_197 : checkRangeFast (s3_checkMid5At) 2813 9 = true := Eq.refl true
theorem s3_m5_chk_201 : checkRangeFast (s3_checkMid5At) 2854 5 = true := Eq.refl true
theorem s3_m5_chk_205 : checkRangeFast (s3_checkMid5At) 2880 11 = true := Eq.refl true
theorem s3_m5_chk_209 : checkRangeFast (s3_checkMid5At) 2918 9 = true := Eq.refl true
theorem s3_m5_chk_213 : checkRangeFast (s3_checkMid5At) 2958 7 = true := Eq.refl true
theorem s3_m5_chk_217 : checkRangeFast (s3_checkMid5At) 2986 11 = true := Eq.refl true
theorem s3_m5_chk_221 : checkRangeFast (s3_checkMid5At) 3024 9 = true := Eq.refl true
theorem s3_m5_chk_225 : checkRangeFast (s3_checkMid5At) 3064 7 = true := Eq.refl true
theorem s3_m5_chk_229 : checkRangeFast (s3_checkMid5At) 3092 11 = true := Eq.refl true
theorem s3_m5_chk_233 : checkRangeFast (s3_checkMid5At) 3130 9 = true := Eq.refl true
theorem s3_m5_chk_237 : checkRangeFast (s3_checkMid5At) 3170 7 = true := Eq.refl true
theorem s3_m5_chk_241 : checkRangeFast (s3_checkMid5At) 3198 11 = true := Eq.refl true
theorem s3_m5_chk_245 : checkRangeFast (s3_checkMid5At) 3236 9 = true := Eq.refl true
theorem s3_m5_chk_249 : checkRangeFast (s3_checkMid5At) 3275 7 = true := Eq.refl true
theorem s3_m5_chk_253 : checkRangeFast (s3_checkMid5At) 3301 11 = true := Eq.refl true
theorem s3_m5_chk_257 : checkRangeFast (s3_checkMid5At) 3340 6 = true := Eq.refl true
theorem s3_m5_chk_261 : checkRangeFast (s3_checkMid5At) 3376 10 = true := Eq.refl true
theorem s3_m5_chk_265 : checkRangeFast (s3_checkMid5At) 3402 11 = true := Eq.refl true
theorem s3_m5_chk_269 : checkRangeFast (s3_checkMid5At) 3442 7 = true := Eq.refl true
theorem s3_m5_chk_273 : checkRangeFast (s3_checkMid5At) 3479 10 = true := Eq.refl true
theorem s3_m5_chk_277 : checkRangeFast (s3_checkMid5At) 3507 9 = true := Eq.refl true
theorem s3_m5_chk_281 : checkRangeFast (s3_checkMid5At) 3547 7 = true := Eq.refl true
theorem s3_m5_chk_285 : checkRangeFast (s3_checkMid5At) 3583 10 = true := Eq.refl true
theorem s3_m5_chk_289 : checkRangeFast (s3_checkMid5At) 3611 8 = true := Eq.refl true
theorem s3_m5_chk_293 : checkRangeFast (s3_checkMid5At) 3648 10 = true := Eq.refl true
theorem s3_m5_chk_297 : checkRangeFast (s3_checkMid5At) 3683 10 = true := Eq.refl true
theorem s3_m5_chk_301 : checkRangeFast (s3_checkMid5At) 3710 8 = true := Eq.refl true
theorem s3_m5_chk_305 : checkRangeFast (s3_checkMid5At) 3746 10 = true := Eq.refl true
theorem s3_m5_chk_309 : checkRangeFast (s3_checkMid5At) 3782 9 = true := Eq.refl true
theorem s3_m5_chk_313 : checkRangeFast (s3_checkMid5At) 3814 6 = true := Eq.refl true
theorem s3_m5_chk_317 : checkRangeFast (s3_checkMid5At) 3846 10 = true := Eq.refl true
theorem s3_m5_chk_321 : checkRangeFast (s3_checkMid5At) 3882 11 = true := Eq.refl true
theorem s3_m5_chk_325 : checkRangeFast (s3_checkMid5At) 3919 3 = true := Eq.refl true
theorem s3_m5_chk_329 : checkRangeFast (s3_checkMid5At) 3949 8 = true := Eq.refl true
theorem s3_m5_chk_333 : checkRangeFast (s3_checkMid5At) 3981 9 = true := Eq.refl true
theorem s3_m5_chk_337 : checkRangeFast (s3_checkMid5At) 4020 5 = true := Eq.refl true
theorem s3_m5_chk_341 : checkRangeFast (s3_checkMid5At) 4044 11 = true := Eq.refl true
theorem s3_m5_chk_345 : checkRangeFast (s3_checkMid5At) 4081 6 = true := Eq.refl true
theorem s3_m5_chk_349 : checkRangeFast (s3_checkMid5At) 4116 10 = true := Eq.refl true
theorem s3_m5_chk_353 : checkRangeFast (s3_checkMid5At) 4142 8 = true := Eq.refl true
theorem s3_m5_chk_357 : checkRangeFast (s3_checkMid5At) 4178 9 = true := Eq.refl true
theorem s3_m5_chk_361 : checkRangeFast (s3_checkMid5At) 4210 9 = true := Eq.refl true
theorem s3_m5_chk_365 : checkRangeFast (s3_checkMid5At) 4238 5 = true := Eq.refl true
theorem s3_m5_chk_369 : checkRangeFast (s3_checkMid5At) 4267 7 = true := Eq.refl true
theorem s3_m5_chk_373 : checkRangeFast (s3_checkMid5At) 4298 8 = true := Eq.refl true
theorem s3_m5_chk_377 : checkRangeFast (s3_checkMid5At) 4334 7 = true := Eq.refl true
theorem s3_m5_chk_381 : checkRangeFast (s3_checkMid5At) 4354 7 = true := Eq.refl true
theorem s3_m5_chk_385 : checkRangeFast (s3_checkMid5At) 4386 9 = true := Eq.refl true
theorem s3_m5_chk_389 : checkRangeFast (s3_checkMid5At) 4416 9 = true := Eq.refl true
theorem s3_m5_chk_393 : checkRangeFast (s3_checkMid5At) 4448 2 = true := Eq.refl true
theorem s3_m5_chk_397 : checkRangeFast (s3_checkMid5At) 4464 6 = true := Eq.refl true
theorem s3_phA_chk_1 : checkRangeFast (s3_checkPhAAt) 26 20 = true := Eq.refl true
theorem s3_phA_chk_5 : checkRangeFast (s3_checkPhAAt) 121 23 = true := Eq.refl true
theorem s3_phA_chk_9 : checkRangeFast (s3_checkPhAAt) 203 7 = true := Eq.refl true
theorem s3_phA_chk_13 : checkRangeFast (s3_checkPhAAt) 230 8 = true := Eq.refl true
theorem s3_phA_chk_17 : checkRangeFast (s3_checkPhAAt) 254 7 = true := Eq.refl true
theorem s3_phA_chk_21 : checkRangeFast (s3_checkPhAAt) 281 7 = true := Eq.refl true
theorem s3_phA_chk_25 : checkRangeFast (s3_checkPhAAt) 303 7 = true := Eq.refl true
theorem s3_phA_chk_29 : checkRangeFast (s3_checkPhAAt) 330 7 = true := Eq.refl true
theorem s3_phA_chk_33 : checkRangeFast (s3_checkPhAAt) 354 5 = true := Eq.refl true
theorem s3_phA_chk_37 : checkRangeFast (s3_checkPhAAt) 379 6 = true := Eq.refl true
theorem s3_phA_chk_41 : checkRangeFast (s3_checkPhAAt) 405 5 = true := Eq.refl true
theorem s3_phA_chk_45 : checkRangeFast (s3_checkPhAAt) 428 7 = true := Eq.refl true
theorem s3_phA_chk_49 : checkRangeFast (s3_checkPhAAt) 454 7 = true := Eq.refl true
theorem s3_phA_chk_53 : checkRangeFast (s3_checkPhAAt) 477 7 = true := Eq.refl true
theorem s3_phA_chk_57 : checkRangeFast (s3_checkPhAAt) 502 7 = true := Eq.refl true
theorem s3_phA_chk_61 : checkRangeFast (s3_checkPhAAt) 523 5 = true := Eq.refl true
theorem s3_phA_chk_65 : checkRangeFast (s3_checkPhAAt) 546 6 = true := Eq.refl true
theorem s3_phA_chk_69 : checkRangeFast (s3_checkPhAAt) 569 6 = true := Eq.refl true
theorem s3_phA_chk_73 : checkRangeFast (s3_checkPhAAt) 586 7 = true := Eq.refl true
theorem s3_phA_chk_77 : checkRangeFast (s3_checkPhAAt) 609 5 = true := Eq.refl true
theorem s3_phA_chk_81 : checkRangeFast (s3_checkPhAAt) 632 2 = true := Eq.refl true
theorem s3_phA_chk_85 : checkRangeFast (s3_checkPhAAt) 644 52 = true := Eq.refl true
theorem s3_phBR_chk_1 : checkRangeFast (s3_checkPhBRAt) 36 38 = true := Eq.refl true
theorem s3_phBR_chk_5 : checkRangeFast (s3_checkPhBRAt) 170 39 = true := Eq.refl true
theorem s3_phBR_chk_9 : checkRangeFast (s3_checkPhBRAt) 304 39 = true := Eq.refl true
theorem s3_phBR_chk_13 : checkRangeFast (s3_checkPhBRAt) 438 40 = true := Eq.refl true
theorem s3_phBR_chk_17 : checkRangeFast (s3_checkPhBRAt) 573 39 = true := Eq.refl true
theorem s3_phBR_chk_21 : checkRangeFast (s3_checkPhBRAt) 704 34 = true := Eq.refl true
theorem s3_phBR_chk_25 : checkRangeFast (s3_checkPhBRAt) 835 38 = true := Eq.refl true
theorem s3_phBR_chk_29 : checkRangeFast (s3_checkPhBRAt) 964 30 = true := Eq.refl true
theorem s3_phBR_chk_33 : checkRangeFast (s3_checkPhBRAt) 1090 36 = true := Eq.refl true
theorem s3_phBR_chk_37 : checkRangeFast (s3_checkPhBRAt) 1221 19 = true := Eq.refl true
theorem s3_phBR0_chk_1 : checkRangeFast (s3_checkPhBR0At) 12 12 = true := Eq.refl true
theorem s3_initRun_chk_1 : checkRangeFast (s3_checkInitRunOne) 2 2 = true := Eq.refl true
theorem s3_initRun_chk_5 : checkRangeFast (s3_checkInitRunOne) 10 2 = true := Eq.refl true
theorem s3_initCor_chk_1 : checkRangeFast (s3_checkInitCornerOne) 1 1 = true := Eq.refl true
theorem s3_initCor_chk_5 : checkRangeFast (s3_checkInitCornerOne) 5 1 = true := Eq.refl true
theorem s3_initCor_chk_9 : checkRangeFast (s3_checkInitCornerOne) 9 1 = true := Eq.refl true
theorem s3_initCor_chk_13 : checkRangeFast (s3_checkInitCornerOne) 13 1 = true := Eq.refl true
theorem s3_initCor_chk_17 : checkRangeFast (s3_checkInitCornerOne) 17 1 = true := Eq.refl true
theorem s3_edge_chk_1 : checkRangeFast (s3_checkEdgeOne) 99 99 = true := Eq.refl true
theorem s3_edge_chk_5 : checkRangeFast (s3_checkEdgeOne) 362 99 = true := Eq.refl true
theorem s3_edge_chk_9 : checkRangeFast (s3_checkEdgeOne) 697 99 = true := Eq.refl true
theorem s3_edge_chk_13 : checkRangeFast (s3_checkEdgeOne) 1009 74 = true := Eq.refl true
theorem s3_edge_chk_17 : checkRangeFast (s3_checkEdgeOne) 1329 50 = true := Eq.refl true
theorem s3_edge_chk_21 : checkRangeFast (s3_checkEdgeOne) 1622 97 = true := Eq.refl true
theorem s3_edge_chk_25 : checkRangeFast (s3_checkEdgeOne) 1982 73 = true := Eq.refl true
theorem s3_edge_chk_29 : checkRangeFast (s3_checkEdgeOne) 2346 97 = true := Eq.refl true
theorem s3_edge_chk_33 : checkRangeFast (s3_checkEdgeOne) 2684 95 = true := Eq.refl true
theorem s3_edge_chk_37 : checkRangeFast (s3_checkEdgeOne) 2992 95 = true := Eq.refl true
theorem s3_edge_chk_41 : checkRangeFast (s3_checkEdgeOne) 3372 95 = true := Eq.refl true
theorem s3_edge_chk_45 : checkRangeFast (s3_checkEdgeOne) 3752 95 = true := Eq.refl true
theorem s3_edge_chk_49 : checkRangeFast (s3_checkEdgeOne) 4117 69 = true := Eq.refl true
theorem s3_edge_chk_53 : checkRangeFast (s3_checkEdgeOne) 4441 93 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleS3
