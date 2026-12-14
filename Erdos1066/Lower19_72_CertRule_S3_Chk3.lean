module

public import Erdos1066.Lower19_72_CertRule_S3_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleS3

open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleFastV2

set_option maxRecDepth 200000

theorem s3_meta_chk_3 : checkRangeFast (s3_checkMetaOne) 1122 374 = true := Eq.refl true
theorem s3_meta_chk_7 : checkRangeFast (s3_checkMetaOne) 2618 374 = true := Eq.refl true
theorem s3_meta_chk_11 : checkRangeFast (s3_checkMetaOne) 4112 373 = true := Eq.refl true
theorem s3_tgt_chk_3 : checkRangeFast (s3_checkTgtOne) 2082 694 = true := Eq.refl true
theorem s3_outPool_chk_3 : checkRangeFast (s3_checkOutPoolOne) 709 236 = true := Eq.refl true
theorem s3_outPool_chk_7 : checkRangeFast (s3_checkOutPoolOne) 1653 236 = true := Eq.refl true
theorem s3_stbl_chk_3 : checkRangeFast (checkStepTblRow s3_stMap s3_rcps s3_stepTbl s3_Ns) 27 9 = true := Eq.refl true
theorem s3_exttbl_chk_3 : checkRangeFast (s3_checkExtTblRow) 48 16 = true := Eq.refl true
theorem s3_exttbl_chk_7 : checkRangeFast (s3_checkExtTblRow) 112 16 = true := Eq.refl true
theorem s3_eo6tbl_chk_3 : checkRangeFast (s3_checkExtO6TblRow) 24 8 = true := Eq.refl true
theorem s3_m5tbl_chk_3 : checkRangeFast (s3_checkBrM5TblRow) 54 30 = true := Eq.refl true
theorem s3_m5tbl_chk_7 : checkRangeFast (s3_checkBrM5TblRow) 145 24 = true := Eq.refl true
theorem s3_m5tbl_chk_11 : checkRangeFast (s3_checkBrM5TblRow) 229 20 = true := Eq.refl true
theorem s3_m5tbl_chk_15 : checkRangeFast (s3_checkBrM5TblRow) 309 20 = true := Eq.refl true
theorem s3_m5tbl_chk_19 : checkRangeFast (s3_checkBrM5TblRow) 385 19 = true := Eq.refl true
theorem s3_m5tbl_chk_23 : checkRangeFast (s3_checkBrM5TblRow) 445 18 = true := Eq.refl true
theorem s3_m5tbl_chk_27 : checkRangeFast (s3_checkBrM5TblRow) 514 13 = true := Eq.refl true
theorem s3_m5tbl_chk_31 : checkRangeFast (s3_checkBrM5TblRow) 568 15 = true := Eq.refl true
theorem s3_m5tbl_chk_35 : checkRangeFast (s3_checkBrM5TblRow) 621 10 = true := Eq.refl true
theorem s3_phATbl_chk_3 : checkRangeFast (s3_checkPhATblRow) 30 10 = true := Eq.refl true
theorem s3_phATbl_chk_7 : checkRangeFast (s3_checkPhATblRow) 70 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_3 : checkRangeFast (s3_checkPhBRTblRow) 30 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_7 : checkRangeFast (s3_checkPhBRTblRow) 70 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_11 : checkRangeFast (s3_checkPhBRTblRow) 110 10 = true := Eq.refl true
theorem s3_phBRTbl_chk_15 : checkRangeFast (s3_checkPhBRTblRow) 150 10 = true := Eq.refl true
theorem s3_vst_chk_3 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 145 73 = true := Eq.refl true
theorem s3_vst_chk_7 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 367 38 = true := Eq.refl true
theorem s3_vst_chk_11 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 514 39 = true := Eq.refl true
theorem s3_vst_chk_15 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 718 60 = true := Eq.refl true
theorem s3_vst_chk_19 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 939 87 = true := Eq.refl true
theorem s3_vst_chk_23 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1175 132 = true := Eq.refl true
theorem s3_vst_chk_27 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1534 49 = true := Eq.refl true
theorem s3_vst_chk_31 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 1844 68 = true := Eq.refl true
theorem s3_vst_chk_35 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2139 48 = true := Eq.refl true
theorem s3_vst_chk_39 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2404 92 = true := Eq.refl true
theorem s3_vst_chk_43 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 2809 109 = true := Eq.refl true
theorem s3_vst_chk_47 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3145 76 = true := Eq.refl true
theorem s3_vst_chk_51 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3465 77 = true := Eq.refl true
theorem s3_vst_chk_55 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 3867 98 = true := Eq.refl true
theorem s3_vst_chk_59 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 4482 153 = true := Eq.refl true
theorem s3_vst_chk_63 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5019 88 = true := Eq.refl true
theorem s3_vst_chk_67 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5486 185 = true := Eq.refl true
theorem s3_vst_chk_71 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5817 34 = true := Eq.refl true
theorem s3_vst_chk_75 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 5953 42 = true := Eq.refl true
theorem s3_vst_chk_79 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6141 48 = true := Eq.refl true
theorem s3_vst_chk_83 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6305 39 = true := Eq.refl true
theorem s3_vst_chk_87 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6475 69 = true := Eq.refl true
theorem s3_vst_chk_91 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6710 52 = true := Eq.refl true
theorem s3_vst_chk_95 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 6890 41 = true := Eq.refl true
theorem s3_vst_chk_99 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7081 38 = true := Eq.refl true
theorem s3_vst_chk_103 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7257 83 = true := Eq.refl true
theorem s3_vst_chk_107 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7543 27 = true := Eq.refl true
theorem s3_vst_chk_111 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7764 58 = true := Eq.refl true
theorem s3_vst_chk_115 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 7974 51 = true := Eq.refl true
theorem s3_vst_chk_119 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8245 51 = true := Eq.refl true
theorem s3_vst_chk_123 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8520 61 = true := Eq.refl true
theorem s3_vst_chk_127 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8672 30 = true := Eq.refl true
theorem s3_vst_chk_131 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 8818 84 = true := Eq.refl true
theorem s3_vst_chk_135 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9143 44 = true := Eq.refl true
theorem s3_vst_chk_139 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9309 68 = true := Eq.refl true
theorem s3_vst_chk_143 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9512 47 = true := Eq.refl true
theorem s3_vst_chk_147 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9746 48 = true := Eq.refl true
theorem s3_vst_chk_151 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 9978 75 = true := Eq.refl true
theorem s3_vst_chk_155 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10246 59 = true := Eq.refl true
theorem s3_vst_chk_159 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10500 76 = true := Eq.refl true
theorem s3_vst_chk_163 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 10775 80 = true := Eq.refl true
theorem s3_vst_chk_167 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11048 109 = true := Eq.refl true
theorem s3_vst_chk_171 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11359 45 = true := Eq.refl true
theorem s3_vst_chk_175 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11666 55 = true := Eq.refl true
theorem s3_vst_chk_179 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 11933 78 = true := Eq.refl true
theorem s3_vst_chk_183 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12197 52 = true := Eq.refl true
theorem s3_vst_chk_187 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12411 51 = true := Eq.refl true
theorem s3_vst_chk_191 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12604 84 = true := Eq.refl true
theorem s3_vst_chk_195 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 12859 55 = true := Eq.refl true
theorem s3_vst_chk_199 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13100 137 = true := Eq.refl true
theorem s3_vst_chk_203 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13457 75 = true := Eq.refl true
theorem s3_vst_chk_207 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 13690 82 = true := Eq.refl true
theorem s3_vst_chk_211 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 14053 93 = true := Eq.refl true
theorem s3_vst_chk_215 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 14435 100 = true := Eq.refl true
theorem s3_vst_chk_219 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 14857 69 = true := Eq.refl true
theorem s3_vst_chk_223 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 15258 124 = true := Eq.refl true
theorem s3_vst_chk_227 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 15641 87 = true := Eq.refl true
theorem s3_vst_chk_231 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 16258 147 = true := Eq.refl true
theorem s3_vst_chk_235 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 16776 74 = true := Eq.refl true
theorem s3_vst_chk_239 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 17147 73 = true := Eq.refl true
theorem s3_vst_chk_243 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 17539 121 = true := Eq.refl true
theorem s3_vst_chk_247 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 17973 301 = true := Eq.refl true
theorem s3_vst_chk_251 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 18639 106 = true := Eq.refl true
theorem s3_vst_chk_255 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19175 76 = true := Eq.refl true
theorem s3_vst_chk_259 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19525 84 = true := Eq.refl true
theorem s3_vst_chk_263 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 19859 89 = true := Eq.refl true
theorem s3_vst_chk_267 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20223 85 = true := Eq.refl true
theorem s3_vst_chk_271 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20588 53 = true := Eq.refl true
theorem s3_vst_chk_275 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 20872 81 = true := Eq.refl true
theorem s3_vst_chk_279 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 21189 78 = true := Eq.refl true
theorem s3_vst_chk_283 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 21549 111 = true := Eq.refl true
theorem s3_vst_chk_287 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 22041 128 = true := Eq.refl true
theorem s3_vst_chk_291 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 22519 217 = true := Eq.refl true
theorem s3_vst_chk_295 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 23223 176 = true := Eq.refl true
theorem s3_vst_chk_299 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 23643 73 = true := Eq.refl true
theorem s3_vst_chk_303 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 23971 69 = true := Eq.refl true
theorem s3_vst_chk_307 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24295 59 = true := Eq.refl true
theorem s3_vst_chk_311 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24660 94 = true := Eq.refl true
theorem s3_vst_chk_315 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 24990 71 = true := Eq.refl true
theorem s3_vst_chk_319 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25195 142 = true := Eq.refl true
theorem s3_vst_chk_323 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25564 55 = true := Eq.refl true
theorem s3_vst_chk_327 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 25849 81 = true := Eq.refl true
theorem s3_vst_chk_331 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26201 84 = true := Eq.refl true
theorem s3_vst_chk_335 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26580 92 = true := Eq.refl true
theorem s3_vst_chk_339 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 26965 92 = true := Eq.refl true
theorem s3_vst_chk_343 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27240 91 = true := Eq.refl true
theorem s3_vst_chk_347 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27531 64 = true := Eq.refl true
theorem s3_vst_chk_351 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 27809 114 = true := Eq.refl true
theorem s3_vst_chk_355 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28204 89 = true := Eq.refl true
theorem s3_vst_chk_359 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28545 87 = true := Eq.refl true
theorem s3_vst_chk_363 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 28958 96 = true := Eq.refl true
theorem s3_vst_chk_367 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 29399 105 = true := Eq.refl true
theorem s3_vst_chk_371 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 29879 127 = true := Eq.refl true
theorem s3_vst_chk_375 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 30379 89 = true := Eq.refl true
theorem s3_vst_chk_379 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 30980 166 = true := Eq.refl true
theorem s3_vst_chk_383 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 31446 104 = true := Eq.refl true
theorem s3_vst_chk_387 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 31970 203 = true := Eq.refl true
theorem s3_vst_chk_391 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32590 48 = true := Eq.refl true
theorem s3_vst_chk_395 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 32808 66 = true := Eq.refl true
theorem s3_vst_chk_399 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33047 79 = true := Eq.refl true
theorem s3_vst_chk_403 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33386 48 = true := Eq.refl true
theorem s3_vst_chk_407 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 33717 89 = true := Eq.refl true
theorem s3_vst_chk_411 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34066 90 = true := Eq.refl true
theorem s3_vst_chk_415 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34387 95 = true := Eq.refl true
theorem s3_vst_chk_419 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 34711 68 = true := Eq.refl true
theorem s3_vst_chk_423 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35178 59 = true := Eq.refl true
theorem s3_vst_chk_427 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35501 111 = true := Eq.refl true
theorem s3_vst_chk_431 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 35865 81 = true := Eq.refl true
theorem s3_vst_chk_435 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 36231 104 = true := Eq.refl true
theorem s3_vst_chk_439 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 36661 104 = true := Eq.refl true
theorem s3_vst_chk_443 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37135 122 = true := Eq.refl true
theorem s3_vst_chk_447 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37503 69 = true := Eq.refl true
theorem s3_vst_chk_451 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 37816 77 = true := Eq.refl true
theorem s3_vst_chk_455 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 38147 126 = true := Eq.refl true
theorem s3_vst_chk_459 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 38693 69 = true := Eq.refl true
theorem s3_vst_chk_463 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 39118 110 = true := Eq.refl true
theorem s3_vst_chk_467 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 39615 127 = true := Eq.refl true
theorem s3_vst_chk_471 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 40114 119 = true := Eq.refl true
theorem s3_vst_chk_475 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 40506 99 = true := Eq.refl true
theorem s3_vst_chk_479 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 41254 171 = true := Eq.refl true
theorem s3_vst_chk_483 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 41774 82 = true := Eq.refl true
theorem s3_vst_chk_487 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 42246 128 = true := Eq.refl true
theorem s3_vst_chk_491 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 42958 163 = true := Eq.refl true
theorem s3_vst_chk_495 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 43504 75 = true := Eq.refl true
theorem s3_vst_chk_499 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 43856 135 = true := Eq.refl true
theorem s3_vst_chk_503 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44216 169 = true := Eq.refl true
theorem s3_vst_chk_507 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 44666 118 = true := Eq.refl true
theorem s3_vst_chk_511 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 45124 116 = true := Eq.refl true
theorem s3_vst_chk_515 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 45514 97 = true := Eq.refl true
theorem s3_vst_chk_519 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 45877 84 = true := Eq.refl true
theorem s3_vst_chk_523 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 46323 130 = true := Eq.refl true
theorem s3_vst_chk_527 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 46814 116 = true := Eq.refl true
theorem s3_vst_chk_531 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 47371 148 = true := Eq.refl true
theorem s3_vst_chk_535 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 47845 256 = true := Eq.refl true
theorem s3_vst_chk_539 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 48487 234 = true := Eq.refl true
theorem s3_vst_chk_543 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49019 72 = true := Eq.refl true
theorem s3_vst_chk_547 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49391 82 = true := Eq.refl true
theorem s3_vst_chk_551 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 49777 104 = true := Eq.refl true
theorem s3_vst_chk_555 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 50224 78 = true := Eq.refl true
theorem s3_vst_chk_559 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 50558 88 = true := Eq.refl true
theorem s3_vst_chk_563 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 50985 108 = true := Eq.refl true
theorem s3_vst_chk_567 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 51475 122 = true := Eq.refl true
theorem s3_vst_chk_571 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 52058 104 = true := Eq.refl true
theorem s3_vst_chk_575 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 52619 128 = true := Eq.refl true
theorem s3_vst_chk_579 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 53094 94 = true := Eq.refl true
theorem s3_vst_chk_583 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 53489 98 = true := Eq.refl true
theorem s3_vst_chk_587 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 53886 138 = true := Eq.refl true
theorem s3_vst_chk_591 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54282 91 = true := Eq.refl true
theorem s3_vst_chk_595 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 54672 89 = true := Eq.refl true
theorem s3_vst_chk_599 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 55002 120 = true := Eq.refl true
theorem s3_vst_chk_603 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 55398 86 = true := Eq.refl true
theorem s3_vst_chk_607 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 55868 102 = true := Eq.refl true
theorem s3_vst_chk_611 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56304 121 = true := Eq.refl true
theorem s3_vst_chk_615 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56680 101 = true := Eq.refl true
theorem s3_vst_chk_619 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 56997 124 = true := Eq.refl true
theorem s3_vst_chk_623 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 57376 85 = true := Eq.refl true
theorem s3_vst_chk_627 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 57842 114 = true := Eq.refl true
theorem s3_vst_chk_631 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 58219 114 = true := Eq.refl true
theorem s3_vst_chk_635 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 58690 118 = true := Eq.refl true
theorem s3_vst_chk_639 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 59162 113 = true := Eq.refl true
theorem s3_vst_chk_643 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 59638 142 = true := Eq.refl true
theorem s3_vst_chk_647 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 60149 122 = true := Eq.refl true
theorem s3_vst_chk_651 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 60981 108 = true := Eq.refl true
theorem s3_vst_chk_655 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 61425 149 = true := Eq.refl true
theorem s3_vst_chk_659 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 62106 157 = true := Eq.refl true
theorem s3_vst_chk_663 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 62623 78 = true := Eq.refl true
theorem s3_vst_chk_667 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63014 78 = true := Eq.refl true
theorem s3_vst_chk_671 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63374 137 = true := Eq.refl true
theorem s3_vst_chk_675 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 63773 131 = true := Eq.refl true
theorem s3_vst_chk_679 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 64212 138 = true := Eq.refl true
theorem s3_vst_chk_683 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 64648 101 = true := Eq.refl true
theorem s3_vst_chk_687 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 65010 81 = true := Eq.refl true
theorem s3_vst_chk_691 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 65452 116 = true := Eq.refl true
theorem s3_vst_chk_695 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 65934 127 = true := Eq.refl true
theorem s3_vst_chk_699 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 66439 130 = true := Eq.refl true
theorem s3_vst_chk_703 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 66973 150 = true := Eq.refl true
theorem s3_vst_chk_707 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 67526 101 = true := Eq.refl true
theorem s3_vst_chk_711 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 68233 148 = true := Eq.refl true
theorem s3_vst_chk_715 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 68747 127 = true := Eq.refl true
theorem s3_vst_chk_719 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 69414 172 = true := Eq.refl true
theorem s3_vst_chk_723 : checkRangeFast (checkVStepAt s3_Ns s3_Nrcp s3_vecs s3_stepTbl s3_vStep) 69969 95 = true := Eq.refl true
theorem s3_pe_chk_3 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 230 80 = true := Eq.refl true
theorem s3_pe_chk_7 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 536 39 = true := Eq.refl true
theorem s3_pe_chk_11 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 712 41 = true := Eq.refl true
theorem s3_pe_chk_15 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 964 47 = true := Eq.refl true
theorem s3_pe_chk_19 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1234 39 = true := Eq.refl true
theorem s3_pe_chk_23 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1438 62 = true := Eq.refl true
theorem s3_pe_chk_27 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 1846 37 = true := Eq.refl true
theorem s3_pe_chk_31 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2013 117 = true := Eq.refl true
theorem s3_pe_chk_35 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2343 59 = true := Eq.refl true
theorem s3_pe_chk_39 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2571 60 = true := Eq.refl true
theorem s3_pe_chk_43 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2795 28 = true := Eq.refl true
theorem s3_pe_chk_47 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 2930 27 = true := Eq.refl true
theorem s3_pe_chk_51 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3074 44 = true := Eq.refl true
theorem s3_pe_chk_55 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3259 23 = true := Eq.refl true
theorem s3_pe_chk_59 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3431 25 = true := Eq.refl true
theorem s3_pe_chk_63 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3554 49 = true := Eq.refl true
theorem s3_pe_chk_67 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3857 17 = true := Eq.refl true
theorem s3_pe_chk_71 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 3971 32 = true := Eq.refl true
theorem s3_pe_chk_75 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4100 25 = true := Eq.refl true
theorem s3_pe_chk_79 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4306 60 = true := Eq.refl true
theorem s3_pe_chk_83 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4636 91 = true := Eq.refl true
theorem s3_pe_chk_87 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 4970 66 = true := Eq.refl true
theorem s3_pe_chk_91 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5254 116 = true := Eq.refl true
theorem s3_pe_chk_95 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5489 23 = true := Eq.refl true
theorem s3_pe_chk_99 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5580 24 = true := Eq.refl true
theorem s3_pe_chk_103 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5750 59 = true := Eq.refl true
theorem s3_pe_chk_107 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 5993 95 = true := Eq.refl true
theorem s3_pe_chk_111 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6236 49 = true := Eq.refl true
theorem s3_pe_chk_115 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6410 51 = true := Eq.refl true
theorem s3_pe_chk_119 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6636 39 = true := Eq.refl true
theorem s3_pe_chk_123 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6841 34 = true := Eq.refl true
theorem s3_pe_chk_127 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 6989 25 = true := Eq.refl true
theorem s3_pe_chk_131 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7163 79 = true := Eq.refl true
theorem s3_pe_chk_135 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7595 74 = true := Eq.refl true
theorem s3_pe_chk_139 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 7965 28 = true := Eq.refl true
theorem s3_pe_chk_143 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8082 28 = true := Eq.refl true
theorem s3_pe_chk_147 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8244 24 = true := Eq.refl true
theorem s3_pe_chk_151 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8465 22 = true := Eq.refl true
theorem s3_pe_chk_155 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8733 46 = true := Eq.refl true
theorem s3_pe_chk_159 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 8991 52 = true := Eq.refl true
theorem s3_pe_chk_163 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9167 45 = true := Eq.refl true
theorem s3_pe_chk_167 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9323 48 = true := Eq.refl true
theorem s3_pe_chk_171 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9520 38 = true := Eq.refl true
theorem s3_pe_chk_175 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9736 45 = true := Eq.refl true
theorem s3_pe_chk_179 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 9875 31 = true := Eq.refl true
theorem s3_pe_chk_183 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10037 43 = true := Eq.refl true
theorem s3_pe_chk_187 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10242 32 = true := Eq.refl true
theorem s3_pe_chk_191 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10443 138 = true := Eq.refl true
theorem s3_pe_chk_195 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 10871 97 = true := Eq.refl true
theorem s3_pe_chk_199 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11187 41 = true := Eq.refl true
theorem s3_pe_chk_203 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11414 25 = true := Eq.refl true
theorem s3_pe_chk_207 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11514 24 = true := Eq.refl true
theorem s3_pe_chk_211 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 11793 64 = true := Eq.refl true
theorem s3_pe_chk_215 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12028 80 = true := Eq.refl true
theorem s3_pe_chk_219 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12324 40 = true := Eq.refl true
theorem s3_pe_chk_223 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12498 45 = true := Eq.refl true
theorem s3_pe_chk_227 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12692 69 = true := Eq.refl true
theorem s3_pe_chk_231 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 12948 44 = true := Eq.refl true
theorem s3_pe_chk_235 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13194 94 = true := Eq.refl true
theorem s3_pe_chk_239 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13398 37 = true := Eq.refl true
theorem s3_pe_chk_243 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13532 78 = true := Eq.refl true
theorem s3_pe_chk_247 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 13801 56 = true := Eq.refl true
theorem s3_pe_chk_251 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14217 92 = true := Eq.refl true
theorem s3_pe_chk_255 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14549 73 = true := Eq.refl true
theorem s3_pe_chk_259 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14814 25 = true := Eq.refl true
theorem s3_pe_chk_263 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 14936 36 = true := Eq.refl true
theorem s3_pe_chk_267 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15274 100 = true := Eq.refl true
theorem s3_pe_chk_271 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15632 39 = true := Eq.refl true
theorem s3_pe_chk_275 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 15805 42 = true := Eq.refl true
theorem s3_pe_chk_279 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16007 34 = true := Eq.refl true
theorem s3_pe_chk_283 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16243 108 = true := Eq.refl true
theorem s3_pe_chk_287 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16478 45 = true := Eq.refl true
theorem s3_pe_chk_291 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16672 52 = true := Eq.refl true
theorem s3_pe_chk_295 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 16911 146 = true := Eq.refl true
theorem s3_pe_chk_299 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17337 57 = true := Eq.refl true
theorem s3_pe_chk_303 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17656 69 = true := Eq.refl true
theorem s3_pe_chk_307 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 17831 37 = true := Eq.refl true
theorem s3_pe_chk_311 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18108 121 = true := Eq.refl true
theorem s3_pe_chk_315 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18345 41 = true := Eq.refl true
theorem s3_pe_chk_319 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18506 69 = true := Eq.refl true
theorem s3_pe_chk_323 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18777 42 = true := Eq.refl true
theorem s3_pe_chk_327 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 18950 32 = true := Eq.refl true
theorem s3_pe_chk_331 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19157 53 = true := Eq.refl true
theorem s3_pe_chk_335 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19527 116 = true := Eq.refl true
theorem s3_pe_chk_339 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 19865 55 = true := Eq.refl true
theorem s3_pe_chk_343 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20085 36 = true := Eq.refl true
theorem s3_pe_chk_347 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20320 98 = true := Eq.refl true
theorem s3_pe_chk_351 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20712 42 = true := Eq.refl true
theorem s3_pe_chk_355 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 20893 70 = true := Eq.refl true
theorem s3_pe_chk_359 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21113 44 = true := Eq.refl true
theorem s3_pe_chk_363 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21248 21 = true := Eq.refl true
theorem s3_pe_chk_367 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21355 34 = true := Eq.refl true
theorem s3_pe_chk_371 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21525 25 = true := Eq.refl true
theorem s3_pe_chk_375 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21647 95 = true := Eq.refl true
theorem s3_pe_chk_379 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21912 25 = true := Eq.refl true
theorem s3_pe_chk_383 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 21999 22 = true := Eq.refl true
theorem s3_pe_chk_387 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22107 10 = true := Eq.refl true
theorem s3_pe_chk_391 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22234 38 = true := Eq.refl true
theorem s3_pe_chk_395 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22405 62 = true := Eq.refl true
theorem s3_pe_chk_399 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22646 111 = true := Eq.refl true
theorem s3_pe_chk_403 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 22919 73 = true := Eq.refl true
theorem s3_pe_chk_407 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23164 35 = true := Eq.refl true
theorem s3_pe_chk_411 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23365 69 = true := Eq.refl true
theorem s3_pe_chk_415 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23554 14 = true := Eq.refl true
theorem s3_pe_chk_419 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23616 18 = true := Eq.refl true
theorem s3_pe_chk_423 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23673 24 = true := Eq.refl true
theorem s3_pe_chk_427 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 23879 70 = true := Eq.refl true
theorem s3_pe_chk_431 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24151 109 = true := Eq.refl true
theorem s3_pe_chk_435 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24372 51 = true := Eq.refl true
theorem s3_pe_chk_439 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24539 38 = true := Eq.refl true
theorem s3_pe_chk_443 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 24724 31 = true := Eq.refl true
theorem s3_pe_chk_447 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25004 56 = true := Eq.refl true
theorem s3_pe_chk_451 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25161 28 = true := Eq.refl true
theorem s3_pe_chk_455 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25279 22 = true := Eq.refl true
theorem s3_pe_chk_459 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25480 59 = true := Eq.refl true
theorem s3_pe_chk_463 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 25704 124 = true := Eq.refl true
theorem s3_pe_chk_467 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26105 100 = true := Eq.refl true
theorem s3_pe_chk_471 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26426 42 = true := Eq.refl true
theorem s3_pe_chk_475 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26652 27 = true := Eq.refl true
theorem s3_pe_chk_479 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26757 18 = true := Eq.refl true
theorem s3_pe_chk_483 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 26890 93 = true := Eq.refl true
theorem s3_pe_chk_487 : checkRangeFast (checkPEdgeByVStepAt s3_Mv s3_pools s3_vStep s3_peByP1) 27134 85 = true := Eq.refl true
theorem s3_node_chk_3 : checkRangeFast (s3_checkNodeAll) 1202 398 = true := Eq.refl true
theorem s3_node_chk_7 : checkRangeFast (s3_checkNodeAll) 2675 383 = true := Eq.refl true
theorem s3_node_chk_11 : checkRangeFast (s3_checkNodeAll) 4338 430 = true := Eq.refl true
theorem s3_node_chk_15 : checkRangeFast (s3_checkNodeAll) 5978 396 = true := Eq.refl true
theorem s3_node_chk_19 : checkRangeFast (s3_checkNodeAll) 7452 399 = true := Eq.refl true
theorem s3_node_chk_23 : checkRangeFast (s3_checkNodeAll) 9109 430 = true := Eq.refl true
theorem s3_node_chk_27 : checkRangeFast (s3_checkNodeAll) 10758 394 = true := Eq.refl true
theorem s3_node_chk_31 : checkRangeFast (s3_checkNodeAll) 12203 427 = true := Eq.refl true
theorem s3_node_chk_35 : checkRangeFast (s3_checkNodeAll) 13877 426 = true := Eq.refl true
theorem s3_node_chk_39 : checkRangeFast (s3_checkNodeAll) 15529 394 = true := Eq.refl true
theorem s3_node_chk_43 : checkRangeFast (s3_checkNodeAll) 16992 404 = true := Eq.refl true
theorem s3_node_chk_47 : checkRangeFast (s3_checkNodeAll) 18645 430 = true := Eq.refl true
theorem s3_node_chk_51 : checkRangeFast (s3_checkNodeAll) 20304 397 = true := Eq.refl true
theorem s3_node_chk_55 : checkRangeFast (s3_checkNodeAll) 21785 378 = true := Eq.refl true
theorem s3_node_chk_59 : checkRangeFast (s3_checkNodeAll) 23415 428 = true := Eq.refl true
theorem s3_node_chk_63 : checkRangeFast (s3_checkNodeAll) 25082 390 = true := Eq.refl true
theorem s3_node_chk_67 : checkRangeFast (s3_checkNodeAll) 26580 368 = true := Eq.refl true
theorem s3_node_chk_71 : checkRangeFast (s3_checkNodeAll) 28179 430 = true := Eq.refl true
theorem s3_node_chk_75 : checkRangeFast (s3_checkNodeAll) 29856 390 = true := Eq.refl true
theorem s3_node_chk_79 : checkRangeFast (s3_checkNodeAll) 31368 353 = true := Eq.refl true
theorem s3_node_chk_83 : checkRangeFast (s3_checkNodeAll) 32949 428 = true := Eq.refl true
theorem s3_node_chk_87 : checkRangeFast (s3_checkNodeAll) 34631 395 = true := Eq.refl true
theorem s3_node_chk_91 : checkRangeFast (s3_checkNodeAll) 36154 318 = true := Eq.refl true
theorem s3_node_chk_95 : checkRangeFast (s3_checkNodeAll) 37719 425 = true := Eq.refl true
theorem s3_node_chk_99 : checkRangeFast (s3_checkNodeAll) 39398 398 = true := Eq.refl true
theorem s3_node_chk_103 : checkRangeFast (s3_checkNodeAll) 40937 329 = true := Eq.refl true
theorem s3_node_chk_107 : checkRangeFast (s3_checkNodeAll) 42476 433 = true := Eq.refl true
theorem s3_node_chk_111 : checkRangeFast (s3_checkNodeAll) 44162 409 = true := Eq.refl true
theorem s3_node_chk_115 : checkRangeFast (s3_checkNodeAll) 45719 336 = true := Eq.refl true
theorem s3_node_chk_119 : checkRangeFast (s3_checkNodeAll) 47246 426 = true := Eq.refl true
theorem s3_node_chk_123 : checkRangeFast (s3_checkNodeAll) 48924 418 = true := Eq.refl true
theorem s3_node_chk_127 : checkRangeFast (s3_checkNodeAll) 50505 334 = true := Eq.refl true
theorem s3_node_chk_131 : checkRangeFast (s3_checkNodeAll) 52003 433 = true := Eq.refl true
theorem s3_node_chk_135 : checkRangeFast (s3_checkNodeAll) 53694 425 = true := Eq.refl true
theorem s3_node_chk_139 : checkRangeFast (s3_checkNodeAll) 55289 345 = true := Eq.refl true
theorem s3_node_chk_143 : checkRangeFast (s3_checkNodeAll) 56769 434 = true := Eq.refl true
theorem s3_node_chk_147 : checkRangeFast (s3_checkNodeAll) 58462 421 = true := Eq.refl true
theorem s3_node_chk_151 : checkRangeFast (s3_checkNodeAll) 60072 332 = true := Eq.refl true
theorem s3_node_chk_155 : checkRangeFast (s3_checkNodeAll) 61532 429 = true := Eq.refl true
theorem s3_node_chk_159 : checkRangeFast (s3_checkNodeAll) 63236 404 = true := Eq.refl true
theorem s3_node_chk_163 : checkRangeFast (s3_checkNodeAll) 64840 345 = true := Eq.refl true
theorem s3_node_chk_167 : checkRangeFast (s3_checkNodeAll) 66292 426 = true := Eq.refl true
theorem s3_node_chk_171 : checkRangeFast (s3_checkNodeAll) 68004 396 = true := Eq.refl true
theorem s3_node_chk_175 : checkRangeFast (s3_checkNodeAll) 69602 367 = true := Eq.refl true
theorem s3_node_chk_179 : checkRangeFast (s3_checkNodeAll) 71058 423 = true := Eq.refl true
theorem s3_node_chk_183 : checkRangeFast (s3_checkNodeAll) 72763 397 = true := Eq.refl true
theorem s3_node_chk_187 : checkRangeFast (s3_checkNodeAll) 74368 379 = true := Eq.refl true
theorem s3_node_chk_191 : checkRangeFast (s3_checkNodeAll) 75843 392 = true := Eq.refl true
theorem s3_node_chk_195 : checkRangeFast (s3_checkNodeAll) 77521 403 = true := Eq.refl true
theorem s3_node_chk_199 : checkRangeFast (s3_checkNodeAll) 79132 397 = true := Eq.refl true
theorem s3_node_chk_203 : checkRangeFast (s3_checkNodeAll) 80605 384 = true := Eq.refl true
theorem s3_node_chk_207 : checkRangeFast (s3_checkNodeAll) 82273 417 = true := Eq.refl true
theorem s3_node_chk_211 : checkRangeFast (s3_checkNodeAll) 83890 402 = true := Eq.refl true
theorem s3_node_chk_215 : checkRangeFast (s3_checkNodeAll) 85353 386 = true := Eq.refl true
theorem s3_node_chk_219 : checkRangeFast (s3_checkNodeAll) 87017 427 = true := Eq.refl true
theorem s3_vext_chk_3 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 2825 913 = true := Eq.refl true
theorem s3_vext_chk_7 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 6367 398 = true := Eq.refl true
theorem s3_vext_chk_11 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 9034 810 = true := Eq.refl true
theorem s3_vext_chk_15 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 12468 919 = true := Eq.refl true
theorem s3_vext_chk_19 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 15414 998 = true := Eq.refl true
theorem s3_vext_chk_23 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 19326 824 = true := Eq.refl true
theorem s3_vext_chk_27 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 22764 971 = true := Eq.refl true
theorem s3_vext_chk_31 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 25764 966 = true := Eq.refl true
theorem s3_vext_chk_35 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 29120 627 = true := Eq.refl true
theorem s3_vext_chk_39 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 32396 755 = true := Eq.refl true
theorem s3_vext_chk_43 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 35657 945 = true := Eq.refl true
theorem s3_vext_chk_47 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 39126 786 = true := Eq.refl true
theorem s3_vext_chk_51 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 42898 869 = true := Eq.refl true
theorem s3_vext_chk_55 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 46494 694 = true := Eq.refl true
theorem s3_vext_chk_59 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 49652 961 = true := Eq.refl true
theorem s3_vext_chk_63 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 52904 729 = true := Eq.refl true
theorem s3_vext_chk_67 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 56380 973 = true := Eq.refl true
theorem s3_vext_chk_71 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 59639 840 = true := Eq.refl true
theorem s3_vext_chk_75 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 63457 996 = true := Eq.refl true
theorem s3_vext_chk_79 : checkRangeFast (checkVExtAt s3_Ns 128 s3_vecs s3_extTbl s3_outPoolsI s3_vExt) 67305 996 = true := Eq.refl true
theorem s3_eo6_chk_3 : checkRangeFast (s3_checkExtO6At) 208 48 = true := Eq.refl true
theorem s3_eo6_chk_7 : checkRangeFast (s3_checkExtO6At) 452 55 = true := Eq.refl true
theorem s3_eo6_chk_11 : checkRangeFast (s3_checkExtO6At) 691 52 = true := Eq.refl true
theorem s3_eo6_chk_15 : checkRangeFast (s3_checkExtO6At) 851 70 = true := Eq.refl true
theorem s3_eo6_chk_19 : checkRangeFast (s3_checkExtO6At) 1088 52 = true := Eq.refl true
theorem s3_eo6_chk_23 : checkRangeFast (s3_checkExtO6At) 1314 33 = true := Eq.refl true
theorem s3_eo6_chk_27 : checkRangeFast (s3_checkExtO6At) 1488 26 = true := Eq.refl true
theorem s3_eo6_chk_31 : checkRangeFast (s3_checkExtO6At) 1667 45 = true := Eq.refl true
theorem s3_eo6_chk_35 : checkRangeFast (s3_checkExtO6At) 1842 47 = true := Eq.refl true
theorem s3_eo6_chk_39 : checkRangeFast (s3_checkExtO6At) 1969 51 = true := Eq.refl true
theorem s3_eo6_chk_43 : checkRangeFast (s3_checkExtO6At) 2122 22 = true := Eq.refl true
theorem s3_eo6_chk_47 : checkRangeFast (s3_checkExtO6At) 2239 17 = true := Eq.refl true
theorem s3_eo6_chk_51 : checkRangeFast (s3_checkExtO6At) 2353 42 = true := Eq.refl true
theorem s3_eo6_chk_55 : checkRangeFast (s3_checkExtO6At) 2445 23 = true := Eq.refl true
theorem s3_eo6_chk_59 : checkRangeFast (s3_checkExtO6At) 2576 54 = true := Eq.refl true
theorem s3_eo6_chk_63 : checkRangeFast (s3_checkExtO6At) 2721 37 = true := Eq.refl true
theorem s3_eo6_chk_67 : checkRangeFast (s3_checkExtO6At) 2869 36 = true := Eq.refl true
theorem s3_eo6_chk_71 : checkRangeFast (s3_checkExtO6At) 2967 45 = true := Eq.refl true
theorem s3_eo6_chk_75 : checkRangeFast (s3_checkExtO6At) 3093 31 = true := Eq.refl true
theorem s3_eo6_chk_79 : checkRangeFast (s3_checkExtO6At) 3190 38 = true := Eq.refl true
theorem s3_eo6_chk_83 : checkRangeFast (s3_checkExtO6At) 3290 13 = true := Eq.refl true
theorem s3_eo6_chk_87 : checkRangeFast (s3_checkExtO6At) 3400 39 = true := Eq.refl true
theorem s3_eo6_chk_91 : checkRangeFast (s3_checkExtO6At) 3546 16 = true := Eq.refl true
theorem s3_eo6_chk_95 : checkRangeFast (s3_checkExtO6At) 3661 45 = true := Eq.refl true
theorem s3_eo6_chk_99 : checkRangeFast (s3_checkExtO6At) 3785 20 = true := Eq.refl true
theorem s3_eo6_chk_103 : checkRangeFast (s3_checkExtO6At) 3909 43 = true := Eq.refl true
theorem s3_eo6_chk_107 : checkRangeFast (s3_checkExtO6At) 4000 11 = true := Eq.refl true
theorem s3_m5_chk_3 : checkRangeFast (s3_checkMid5At) 107 36 = true := Eq.refl true
theorem s3_m5_chk_7 : checkRangeFast (s3_checkMid5At) 245 41 = true := Eq.refl true
theorem s3_m5_chk_11 : checkRangeFast (s3_checkMid5At) 386 35 = true := Eq.refl true
theorem s3_m5_chk_15 : checkRangeFast (s3_checkMid5At) 529 35 = true := Eq.refl true
theorem s3_m5_chk_19 : checkRangeFast (s3_checkMid5At) 674 28 = true := Eq.refl true
theorem s3_m5_chk_23 : checkRangeFast (s3_checkMid5At) 806 37 = true := Eq.refl true
theorem s3_m5_chk_27 : checkRangeFast (s3_checkMid5At) 951 26 = true := Eq.refl true
theorem s3_m5_chk_31 : checkRangeFast (s3_checkMid5At) 1086 37 = true := Eq.refl true
theorem s3_m5_chk_35 : checkRangeFast (s3_checkMid5At) 1227 33 = true := Eq.refl true
theorem s3_m5_chk_39 : checkRangeFast (s3_checkMid5At) 1361 14 = true := Eq.refl true
theorem s3_m5_chk_43 : checkRangeFast (s3_checkMid5At) 1404 10 = true := Eq.refl true
theorem s3_m5_chk_47 : checkRangeFast (s3_checkMid5At) 1447 4 = true := Eq.refl true
theorem s3_m5_chk_51 : checkRangeFast (s3_checkMid5At) 1477 10 = true := Eq.refl true
theorem s3_m5_chk_55 : checkRangeFast (s3_checkMid5At) 1516 6 = true := Eq.refl true
theorem s3_m5_chk_59 : checkRangeFast (s3_checkMid5At) 1554 10 = true := Eq.refl true
theorem s3_m5_chk_63 : checkRangeFast (s3_checkMid5At) 1594 11 = true := Eq.refl true
theorem s3_m5_chk_67 : checkRangeFast (s3_checkMid5At) 1624 9 = true := Eq.refl true
theorem s3_m5_chk_71 : checkRangeFast (s3_checkMid5At) 1665 11 = true := Eq.refl true
theorem s3_m5_chk_75 : checkRangeFast (s3_checkMid5At) 1701 11 = true := Eq.refl true
theorem s3_m5_chk_79 : checkRangeFast (s3_checkMid5At) 1740 11 = true := Eq.refl true
theorem s3_m5_chk_83 : checkRangeFast (s3_checkMid5At) 1777 7 = true := Eq.refl true
theorem s3_m5_chk_87 : checkRangeFast (s3_checkMid5At) 1813 9 = true := Eq.refl true
theorem s3_m5_chk_91 : checkRangeFast (s3_checkMid5At) 1848 12 = true := Eq.refl true
theorem s3_m5_chk_95 : checkRangeFast (s3_checkMid5At) 1890 9 = true := Eq.refl true
theorem s3_m5_chk_99 : checkRangeFast (s3_checkMid5At) 1931 7 = true := Eq.refl true
theorem s3_m5_chk_103 : checkRangeFast (s3_checkMid5At) 1959 11 = true := Eq.refl true
theorem s3_m5_chk_107 : checkRangeFast (s3_checkMid5At) 2002 5 = true := Eq.refl true
theorem s3_m5_chk_111 : checkRangeFast (s3_checkMid5At) 2038 10 = true := Eq.refl true
theorem s3_m5_chk_115 : checkRangeFast (s3_checkMid5At) 2077 11 = true := Eq.refl true
theorem s3_m5_chk_119 : checkRangeFast (s3_checkMid5At) 2110 7 = true := Eq.refl true
theorem s3_m5_chk_123 : checkRangeFast (s3_checkMid5At) 2147 10 = true := Eq.refl true
theorem s3_m5_chk_127 : checkRangeFast (s3_checkMid5At) 2186 8 = true := Eq.refl true
theorem s3_m5_chk_131 : checkRangeFast (s3_checkMid5At) 2222 10 = true := Eq.refl true
theorem s3_m5_chk_135 : checkRangeFast (s3_checkMid5At) 2262 4 = true := Eq.refl true
theorem s3_m5_chk_139 : checkRangeFast (s3_checkMid5At) 2292 10 = true := Eq.refl true
theorem s3_m5_chk_143 : checkRangeFast (s3_checkMid5At) 2331 6 = true := Eq.refl true
theorem s3_m5_chk_147 : checkRangeFast (s3_checkMid5At) 2368 10 = true := Eq.refl true
theorem s3_m5_chk_151 : checkRangeFast (s3_checkMid5At) 2405 11 = true := Eq.refl true
theorem s3_m5_chk_155 : checkRangeFast (s3_checkMid5At) 2436 7 = true := Eq.refl true
theorem s3_m5_chk_159 : checkRangeFast (s3_checkMid5At) 2473 10 = true := Eq.refl true
theorem s3_m5_chk_163 : checkRangeFast (s3_checkMid5At) 2506 10 = true := Eq.refl true
theorem s3_m5_chk_167 : checkRangeFast (s3_checkMid5At) 2544 9 = true := Eq.refl true
theorem s3_m5_chk_171 : checkRangeFast (s3_checkMid5At) 2586 5 = true := Eq.refl true
theorem s3_m5_chk_175 : checkRangeFast (s3_checkMid5At) 2612 11 = true := Eq.refl true
theorem s3_m5_chk_179 : checkRangeFast (s3_checkMid5At) 2653 6 = true := Eq.refl true
theorem s3_m5_chk_183 : checkRangeFast (s3_checkMid5At) 2688 10 = true := Eq.refl true
theorem s3_m5_chk_187 : checkRangeFast (s3_checkMid5At) 2726 10 = true := Eq.refl true
theorem s3_m5_chk_191 : checkRangeFast (s3_checkMid5At) 2757 8 = true := Eq.refl true
theorem s3_m5_chk_195 : checkRangeFast (s3_checkMid5At) 2795 10 = true := Eq.refl true
theorem s3_m5_chk_199 : checkRangeFast (s3_checkMid5At) 2833 10 = true := Eq.refl true
theorem s3_m5_chk_203 : checkRangeFast (s3_checkMid5At) 2863 8 = true := Eq.refl true
theorem s3_m5_chk_207 : checkRangeFast (s3_checkMid5At) 2901 10 = true := Eq.refl true
theorem s3_m5_chk_211 : checkRangeFast (s3_checkMid5At) 2938 10 = true := Eq.refl true
theorem s3_m5_chk_215 : checkRangeFast (s3_checkMid5At) 2969 8 = true := Eq.refl true
theorem s3_m5_chk_219 : checkRangeFast (s3_checkMid5At) 3007 10 = true := Eq.refl true
theorem s3_m5_chk_223 : checkRangeFast (s3_checkMid5At) 3044 10 = true := Eq.refl true
theorem s3_m5_chk_227 : checkRangeFast (s3_checkMid5At) 3075 8 = true := Eq.refl true
theorem s3_m5_chk_231 : checkRangeFast (s3_checkMid5At) 3113 10 = true := Eq.refl true
theorem s3_m5_chk_235 : checkRangeFast (s3_checkMid5At) 3150 10 = true := Eq.refl true
theorem s3_m5_chk_239 : checkRangeFast (s3_checkMid5At) 3181 8 = true := Eq.refl true
theorem s3_m5_chk_243 : checkRangeFast (s3_checkMid5At) 3219 10 = true := Eq.refl true
theorem s3_m5_chk_247 : checkRangeFast (s3_checkMid5At) 3255 10 = true := Eq.refl true
theorem s3_m5_chk_251 : checkRangeFast (s3_checkMid5At) 3285 8 = true := Eq.refl true
theorem s3_m5_chk_255 : checkRangeFast (s3_checkMid5At) 3320 10 = true := Eq.refl true
theorem s3_m5_chk_259 : checkRangeFast (s3_checkMid5At) 3355 11 = true := Eq.refl true
theorem s3_m5_chk_263 : checkRangeFast (s3_checkMid5At) 3390 6 = true := Eq.refl true
theorem s3_m5_chk_267 : checkRangeFast (s3_checkMid5At) 3422 10 = true := Eq.refl true
theorem s3_m5_chk_271 : checkRangeFast (s3_checkMid5At) 3458 11 = true := Eq.refl true
theorem s3_m5_chk_275 : checkRangeFast (s3_checkMid5At) 3495 4 = true := Eq.refl true
theorem s3_m5_chk_279 : checkRangeFast (s3_checkMid5At) 3527 10 = true := Eq.refl true
theorem s3_m5_chk_283 : checkRangeFast (s3_checkMid5At) 3563 10 = true := Eq.refl true
theorem s3_m5_chk_287 : checkRangeFast (s3_checkMid5At) 3600 3 = true := Eq.refl true
theorem s3_m5_chk_291 : checkRangeFast (s3_checkMid5At) 3630 8 = true := Eq.refl true
theorem s3_m5_chk_295 : checkRangeFast (s3_checkMid5At) 3664 9 = true := Eq.refl true
theorem s3_m5_chk_299 : checkRangeFast (s3_checkMid5At) 3703 4 = true := Eq.refl true
theorem s3_m5_chk_303 : checkRangeFast (s3_checkMid5At) 3726 11 = true := Eq.refl true
theorem s3_m5_chk_307 : checkRangeFast (s3_checkMid5At) 3765 8 = true := Eq.refl true
theorem s3_m5_chk_311 : checkRangeFast (s3_checkMid5At) 3801 10 = true := Eq.refl true
theorem s3_m5_chk_315 : checkRangeFast (s3_checkMid5At) 3826 11 = true := Eq.refl true
theorem s3_m5_chk_319 : checkRangeFast (s3_checkMid5At) 3866 7 = true := Eq.refl true
theorem s3_m5_chk_323 : checkRangeFast (s3_checkMid5At) 3903 10 = true := Eq.refl true
theorem s3_m5_chk_327 : checkRangeFast (s3_checkMid5At) 3930 8 = true := Eq.refl true
theorem s3_m5_chk_331 : checkRangeFast (s3_checkMid5At) 3966 9 = true := Eq.refl true
theorem s3_m5_chk_335 : checkRangeFast (s3_checkMid5At) 4000 10 = true := Eq.refl true
theorem s3_m5_chk_339 : checkRangeFast (s3_checkMid5At) 4028 8 = true := Eq.refl true
theorem s3_m5_chk_343 : checkRangeFast (s3_checkMid5At) 4063 9 = true := Eq.refl true
theorem s3_m5_chk_347 : checkRangeFast (s3_checkMid5At) 4096 10 = true := Eq.refl true
theorem s3_m5_chk_351 : checkRangeFast (s3_checkMid5At) 4131 3 = true := Eq.refl true
theorem s3_m5_chk_355 : checkRangeFast (s3_checkMid5At) 4161 8 = true := Eq.refl true
theorem s3_m5_chk_359 : checkRangeFast (s3_checkMid5At) 4192 8 = true := Eq.refl true
theorem s3_m5_chk_363 : checkRangeFast (s3_checkMid5At) 4228 7 = true := Eq.refl true
theorem s3_m5_chk_367 : checkRangeFast (s3_checkMid5At) 4249 8 = true := Eq.refl true
theorem s3_m5_chk_371 : checkRangeFast (s3_checkMid5At) 4283 9 = true := Eq.refl true
theorem s3_m5_chk_375 : checkRangeFast (s3_checkMid5At) 4316 9 = true := Eq.refl true
theorem s3_m5_chk_379 : checkRangeFast (s3_checkMid5At) 4344 4 = true := Eq.refl true
theorem s3_m5_chk_383 : checkRangeFast (s3_checkMid5At) 4371 6 = true := Eq.refl true
theorem s3_m5_chk_387 : checkRangeFast (s3_checkMid5At) 4402 7 = true := Eq.refl true
theorem s3_m5_chk_391 : checkRangeFast (s3_checkMid5At) 4434 8 = true := Eq.refl true
theorem s3_m5_chk_395 : checkRangeFast (s3_checkMid5At) 4453 6 = true := Eq.refl true
theorem s3_phA_chk_3 : checkRangeFast (s3_checkPhAAt) 72 23 = true := Eq.refl true
theorem s3_phA_chk_7 : checkRangeFast (s3_checkPhAAt) 170 23 = true := Eq.refl true
theorem s3_phA_chk_11 : checkRangeFast (s3_checkPhAAt) 217 6 = true := Eq.refl true
theorem s3_phA_chk_15 : checkRangeFast (s3_checkPhAAt) 242 5 = true := Eq.refl true
theorem s3_phA_chk_19 : checkRangeFast (s3_checkPhAAt) 269 5 = true := Eq.refl true
theorem s3_phA_chk_23 : checkRangeFast (s3_checkPhAAt) 295 3 = true := Eq.refl true
theorem s3_phA_chk_27 : checkRangeFast (s3_checkPhAAt) 317 8 = true := Eq.refl true
theorem s3_phA_chk_31 : checkRangeFast (s3_checkPhAAt) 344 7 = true := Eq.refl true
theorem s3_phA_chk_35 : checkRangeFast (s3_checkPhAAt) 366 6 = true := Eq.refl true
theorem s3_phA_chk_39 : checkRangeFast (s3_checkPhAAt) 391 7 = true := Eq.refl true
theorem s3_phA_chk_43 : checkRangeFast (s3_checkPhAAt) 415 7 = true := Eq.refl true
theorem s3_phA_chk_47 : checkRangeFast (s3_checkPhAAt) 441 6 = true := Eq.refl true
theorem s3_phA_chk_51 : checkRangeFast (s3_checkPhAAt) 466 5 = true := Eq.refl true
theorem s3_phA_chk_55 : checkRangeFast (s3_checkPhAAt) 491 6 = true := Eq.refl true
theorem s3_phA_chk_59 : checkRangeFast (s3_checkPhAAt) 515 6 = true := Eq.refl true
theorem s3_phA_chk_63 : checkRangeFast (s3_checkPhAAt) 535 5 = true := Eq.refl true
theorem s3_phA_chk_67 : checkRangeFast (s3_checkPhAAt) 557 6 = true := Eq.refl true
theorem s3_phA_chk_71 : checkRangeFast (s3_checkPhAAt) 578 4 = true := Eq.refl true
theorem s3_phA_chk_75 : checkRangeFast (s3_checkPhAAt) 598 6 = true := Eq.refl true
theorem s3_phA_chk_79 : checkRangeFast (s3_checkPhAAt) 620 6 = true := Eq.refl true
theorem s3_phA_chk_83 : checkRangeFast (s3_checkPhAAt) 637 3 = true := Eq.refl true
theorem s3_phBR_chk_3 : checkRangeFast (s3_checkPhBRAt) 102 32 = true := Eq.refl true
theorem s3_phBR_chk_7 : checkRangeFast (s3_checkPhBRAt) 236 32 = true := Eq.refl true
theorem s3_phBR_chk_11 : checkRangeFast (s3_checkPhBRAt) 368 33 = true := Eq.refl true
theorem s3_phBR_chk_15 : checkRangeFast (s3_checkPhBRAt) 501 36 = true := Eq.refl true
theorem s3_phBR_chk_19 : checkRangeFast (s3_checkPhBRAt) 637 34 = true := Eq.refl true
theorem s3_phBR_chk_23 : checkRangeFast (s3_checkPhBRAt) 773 27 = true := Eq.refl true
theorem s3_phBR_chk_27 : checkRangeFast (s3_checkPhBRAt) 897 32 = true := Eq.refl true
theorem s3_phBR_chk_31 : checkRangeFast (s3_checkPhBRAt) 1027 28 = true := Eq.refl true
theorem s3_phBR_chk_35 : checkRangeFast (s3_checkPhBRAt) 1149 35 = true := Eq.refl true
theorem s3_phBR0_chk_3 : checkRangeFast (s3_checkPhBR0At) 36 12 = true := Eq.refl true
theorem s3_initRun_chk_3 : checkRangeFast (s3_checkInitRunOne) 6 2 = true := Eq.refl true
theorem s3_initRun_chk_7 : checkRangeFast (s3_checkInitRunOne) 14 2 = true := Eq.refl true
theorem s3_initCor_chk_3 : checkRangeFast (s3_checkInitCornerOne) 3 1 = true := Eq.refl true
theorem s3_initCor_chk_7 : checkRangeFast (s3_checkInitCornerOne) 7 1 = true := Eq.refl true
theorem s3_initCor_chk_11 : checkRangeFast (s3_checkInitCornerOne) 11 1 = true := Eq.refl true
theorem s3_initCor_chk_15 : checkRangeFast (s3_checkInitCornerOne) 15 1 = true := Eq.refl true
theorem s3_edge_chk_3 : checkRangeFast (s3_checkEdgeOne) 236 75 = true := Eq.refl true
theorem s3_edge_chk_7 : checkRangeFast (s3_checkEdgeOne) 536 99 = true := Eq.refl true
theorem s3_edge_chk_11 : checkRangeFast (s3_checkEdgeOne) 895 83 = true := Eq.refl true
theorem s3_edge_chk_15 : checkRangeFast (s3_checkEdgeOne) 1181 98 = true := Eq.refl true
theorem s3_edge_chk_19 : checkRangeFast (s3_checkEdgeOne) 1477 96 = true := Eq.refl true
theorem s3_edge_chk_23 : checkRangeFast (s3_checkEdgeOne) 1816 97 = true := Eq.refl true
theorem s3_edge_chk_27 : checkRangeFast (s3_checkEdgeOne) 2152 97 = true := Eq.refl true
theorem s3_edge_chk_31 : checkRangeFast (s3_checkEdgeOne) 2540 73 = true := Eq.refl true
theorem s3_edge_chk_35 : checkRangeFast (s3_checkEdgeOne) 2802 95 = true := Eq.refl true
theorem s3_edge_chk_39 : checkRangeFast (s3_checkEdgeOne) 3182 95 = true := Eq.refl true
theorem s3_edge_chk_43 : checkRangeFast (s3_checkEdgeOne) 3562 95 = true := Eq.refl true
theorem s3_edge_chk_47 : checkRangeFast (s3_checkEdgeOne) 3930 94 = true := Eq.refl true
theorem s3_edge_chk_51 : checkRangeFast (s3_checkEdgeOne) 4279 69 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleS3
