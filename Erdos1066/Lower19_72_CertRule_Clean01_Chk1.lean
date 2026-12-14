module

public import Erdos1066.Lower19_72_CertRule_Clean01_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleClean01

open Erdos1066.Lower19_72.CertRuleFast
open Erdos1066.Lower19_72.CertRuleFastV2

set_option maxRecDepth 200000

private theorem checkRangeFast_append {f : Nat → Bool} {s a b : Nat}
    (ha : checkRangeFast f s a = true) (hb : checkRangeFast f (s + a) b = true) :
    checkRangeFast f s (a + b) = true := by
  induction a generalizing s with
  | zero => simpa using hb
  | succ n ih =>
    rw [Nat.succ_add]
    unfold checkRangeFast at ha ⊢
    cases hf : f s with
    | false => rw [hf] at ha; cases ha
    | true => rw [hf] at ha; exact ih ha (by simpa only [Nat.succ_add, Nat.add_succ] using hb)

private theorem checkRangeFast_quad {f : Nat → Bool} {s s2 s3 s4 a b c d total : Nat}
    (h1 : checkRangeFast f s a = true)
    (h2 : checkRangeFast f s2 b = true)
    (h3 : checkRangeFast f s3 c = true)
    (h4 : checkRangeFast f s4 d = true)
    (hs2 : s + a = s2) (hs3 : s2 + b = s3) (hs4 : s3 + c = s4) (htot : a + b + c + d = total) :
    checkRangeFast f s total = true := by
  subst hs2 hs3 hs4 htot
  exact checkRangeFast_append
    (checkRangeFast_append (checkRangeFast_append h1 h2) (by simpa [Nat.add_assoc] using h3))
    (by simpa [Nat.add_assoc] using h4)

theorem clean01_outPool_chk_1 : checkRangeFast (clean01_checkOutPoolOne) 232 232 = true := Eq.refl true
theorem clean01_outPool_chk_5 : checkRangeFast (clean01_checkOutPoolOne) 1160 232 = true := Eq.refl true
theorem clean01_outPool_chk_9 : checkRangeFast (clean01_checkOutPoolOne) 2088 232 = true := Eq.refl true
theorem clean01_exttbl_chk_1 : checkRangeFast (clean01_checkExtTblRow) 16 16 = true := Eq.refl true
theorem clean01_gMeta_chk_1 : checkRangeFast (clean01_checkGMetaOne) 536 536 = true := Eq.refl true
theorem clean01_gMeta_chk_5 : checkRangeFast (clean01_checkGMetaOne) 2677 535 = true := Eq.refl true
theorem clean01_gTrans_chk_1 : checkRangeFast (clean01_checkGTransOne) 390 390 = true := Eq.refl true
theorem clean01_gTrans_chk_5 : checkRangeFast (clean01_checkGTransOne) 1948 389 = true := Eq.refl true
theorem clean01_gTrans_chk_9 : checkRangeFast (clean01_checkGTransOne) 3504 389 = true := Eq.refl true
theorem clean01_tgt_chk_1 : checkRangeFast (clean01_checkTgtOne) 536 536 = true := Eq.refl true
theorem clean01_tgt_chk_5 : checkRangeFast (clean01_checkTgtOne) 2677 535 = true := Eq.refl true
theorem clean01_stbl_chk_1 : checkRangeFast (checkStepTblRow clean01_stMap clean01_rcps clean01_stepTbl clean01_Ns) 8 7 = true := Eq.refl true
theorem clean01_vst_chk_1 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 74 60 = true := Eq.refl true
theorem clean01_vst_chk_5 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 308 52 = true := Eq.refl true
theorem clean01_vst_chk_9 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 560 25 = true := Eq.refl true
theorem clean01_vst_chk_13 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 779 50 = true := Eq.refl true
theorem clean01_vst_chk_17 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1008 60 = true := Eq.refl true
theorem clean01_vst_chk_21 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1218 69 = true := Eq.refl true
theorem clean01_vst_chk_25 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1521 71 = true := Eq.refl true
theorem clean01_vst_chk_29 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1730 95 = true := Eq.refl true
theorem clean01_vst_chk_33 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1992 54 = true := Eq.refl true
theorem clean01_vst_chk_37 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2184 89 = true := Eq.refl true
theorem clean01_vst_chk_41 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2474 85 = true := Eq.refl true
theorem clean01_vst_chk_45 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2731 67 = true := Eq.refl true
theorem clean01_vst_chk_49 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3087 88 = true := Eq.refl true
theorem clean01_vst_chk_53 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3396 64 = true := Eq.refl true
theorem clean01_vst_chk_57 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3767 115 = true := Eq.refl true
theorem clean01_vst_chk_61 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4117 67 = true := Eq.refl true
theorem clean01_vst_chk_65 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4503 105 = true := Eq.refl true
theorem clean01_vst_chk_69 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4841 71 = true := Eq.refl true
theorem clean01_vst_chk_73 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 5281 126 = true := Eq.refl true
theorem clean01_vst_chk_77 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 5704 95 = true := Eq.refl true
theorem clean01_vst_chk_81 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 6246 94 = true := Eq.refl true
theorem clean01_vst_chk_85 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 6675 191 = true := Eq.refl true
theorem clean01_vst_chk_89 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 7272 91 = true := Eq.refl true
theorem clean01_vst_chk_93 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 7787 140 = true := Eq.refl true
theorem clean01_vst_chk_97 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 8244 177 = true := Eq.refl true
theorem clean01_vst_chk_101 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 8823 82 = true := Eq.refl true
theorem clean01_vst_chk_105 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 9333 110 = true := Eq.refl true
theorem clean01_vst_chk_109 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 9825 133 = true := Eq.refl true
theorem clean01_vst_chk_113 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 10306 107 = true := Eq.refl true
theorem clean01_vst_chk_117 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 10685 136 = true := Eq.refl true
theorem clean01_vst_chk_121 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 11184 108 = true := Eq.refl true
theorem clean01_vst_chk_125 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 11690 155 = true := Eq.refl true
theorem clean01_vst_chk_129 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 12239 130 = true := Eq.refl true
theorem clean01_vst_chk_133 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 12753 147 = true := Eq.refl true
theorem clean01_vst_chk_137 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13334 220 = true := Eq.refl true
theorem clean01_vst_chk_141 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13733 55 = true := Eq.refl true
theorem clean01_vst_chk_145 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13924 53 = true := Eq.refl true
theorem clean01_vst_chk_149 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14167 40 = true := Eq.refl true
theorem clean01_vst_chk_153 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14431 45 = true := Eq.refl true
theorem clean01_vst_chk_157 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14731 73 = true := Eq.refl true
theorem clean01_vst_chk_161 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15032 78 = true := Eq.refl true
theorem clean01_vst_chk_165 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15370 80 = true := Eq.refl true
theorem clean01_vst_chk_169 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15711 103 = true := Eq.refl true
theorem clean01_vst_chk_173 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16156 106 = true := Eq.refl true
theorem clean01_vst_chk_177 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16506 68 = true := Eq.refl true
theorem clean01_vst_chk_181 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16773 60 = true := Eq.refl true
theorem clean01_vst_chk_185 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17056 67 = true := Eq.refl true
theorem clean01_vst_chk_189 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17423 67 = true := Eq.refl true
theorem clean01_vst_chk_193 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17778 70 = true := Eq.refl true
theorem clean01_vst_chk_197 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 18182 93 = true := Eq.refl true
theorem clean01_vst_chk_201 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 18611 88 = true := Eq.refl true
theorem clean01_vst_chk_205 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19075 60 = true := Eq.refl true
theorem clean01_vst_chk_209 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19437 75 = true := Eq.refl true
theorem clean01_vst_chk_213 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19735 97 = true := Eq.refl true
theorem clean01_vst_chk_217 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 20089 84 = true := Eq.refl true
theorem clean01_vst_chk_221 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 20467 107 = true := Eq.refl true
theorem clean01_vst_chk_225 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 20841 98 = true := Eq.refl true
theorem clean01_vst_chk_229 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 21255 93 = true := Eq.refl true
theorem clean01_vst_chk_233 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 21662 102 = true := Eq.refl true
theorem clean01_vst_chk_237 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 22082 93 = true := Eq.refl true
theorem clean01_vst_chk_241 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 22578 128 = true := Eq.refl true
theorem clean01_vst_chk_245 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 23051 159 = true := Eq.refl true
theorem clean01_vst_chk_249 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 23531 172 = true := Eq.refl true
theorem clean01_vst_chk_253 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 24044 144 = true := Eq.refl true
theorem clean01_vst_chk_257 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 24560 137 = true := Eq.refl true
theorem clean01_vst_chk_261 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 25056 143 = true := Eq.refl true
theorem clean01_vst_chk_265 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 25532 118 = true := Eq.refl true
theorem clean01_vst_chk_269 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 26098 75 = true := Eq.refl true
theorem clean01_vst_chk_273 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 26448 87 = true := Eq.refl true
theorem clean01_vst_chk_277 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 26816 134 = true := Eq.refl true
theorem clean01_vst_chk_281 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 27245 88 = true := Eq.refl true
theorem clean01_vst_chk_285 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 27637 91 = true := Eq.refl true
theorem clean01_vst_chk_289 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 28024 142 = true := Eq.refl true
theorem clean01_vst_chk_293 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 28529 121 = true := Eq.refl true
theorem clean01_vst_chk_297 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 29012 129 = true := Eq.refl true
theorem clean01_vst_chk_301 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 29511 117 = true := Eq.refl true
theorem clean01_vst_chk_305 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 29995 128 = true := Eq.refl true
theorem clean01_vst_chk_309 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 30479 138 = true := Eq.refl true
theorem clean01_vst_chk_313 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 30946 72 = true := Eq.refl true
theorem clean01_vst_chk_317 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31247 82 = true := Eq.refl true
theorem clean01_vst_chk_321 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31630 91 = true := Eq.refl true
theorem clean01_vst_chk_325 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 32045 83 = true := Eq.refl true
theorem clean01_vst_chk_329 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 32486 81 = true := Eq.refl true
theorem clean01_vst_chk_333 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 32894 136 = true := Eq.refl true
theorem clean01_vst_chk_337 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 33387 91 = true := Eq.refl true
theorem clean01_vst_chk_341 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 33755 75 = true := Eq.refl true
theorem clean01_vst_chk_345 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 34158 103 = true := Eq.refl true
theorem clean01_vst_chk_349 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 34630 124 = true := Eq.refl true
theorem clean01_vst_chk_353 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 35138 116 = true := Eq.refl true
theorem clean01_vst_chk_357 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 35621 112 = true := Eq.refl true
theorem clean01_vst_chk_361 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 36101 108 = true := Eq.refl true
theorem clean01_vst_chk_365 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 36612 104 = true := Eq.refl true
theorem clean01_vst_chk_369 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 37105 110 = true := Eq.refl true
theorem clean01_vst_chk_373 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 37580 103 = true := Eq.refl true
theorem clean01_vst_chk_377 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 38069 133 = true := Eq.refl true
theorem clean01_vst_chk_381 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 38527 89 = true := Eq.refl true
theorem clean01_vst_chk_385 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 38953 95 = true := Eq.refl true
theorem clean01_vst_chk_389 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 39399 139 = true := Eq.refl true
theorem clean01_vst_chk_393 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 39866 113 = true := Eq.refl true
theorem clean01_vst_chk_397 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 40329 91 = true := Eq.refl true
theorem clean01_vst_chk_401 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 40750 147 = true := Eq.refl true
theorem clean01_vst_chk_405 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 41307 126 = true := Eq.refl true
theorem clean01_vst_chk_409 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 41789 125 = true := Eq.refl true
theorem clean01_vst_chk_413 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 42293 119 = true := Eq.refl true
theorem clean01_vst_chk_417 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 42728 88 = true := Eq.refl true
theorem clean01_vst_chk_421 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 43118 92 = true := Eq.refl true
theorem clean01_vst_chk_425 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 43535 106 = true := Eq.refl true
theorem clean01_vst_chk_429 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 43953 104 = true := Eq.refl true
theorem clean01_vst_chk_433 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 44383 116 = true := Eq.refl true
theorem clean01_vst_chk_437 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 44773 148 = true := Eq.refl true
theorem clean01_vst_chk_441 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 45230 77 = true := Eq.refl true
theorem clean01_vst_chk_445 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 45684 105 = true := Eq.refl true
theorem clean01_vst_chk_449 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 46159 101 = true := Eq.refl true
theorem clean01_vst_chk_453 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 46638 127 = true := Eq.refl true
theorem clean01_vst_chk_457 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 47113 99 = true := Eq.refl true
theorem clean01_vst_chk_461 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 47505 161 = true := Eq.refl true
theorem clean01_vst_chk_465 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 47954 148 = true := Eq.refl true
theorem clean01_vst_chk_469 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 48420 106 = true := Eq.refl true
theorem clean01_vst_chk_473 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 48893 116 = true := Eq.refl true
theorem clean01_vst_chk_477 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 49414 111 = true := Eq.refl true
theorem clean01_vst_chk_481 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 49829 199 = true := Eq.refl true
theorem clean01_vst_chk_485 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 50376 95 = true := Eq.refl true
theorem clean01_vst_chk_489 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 50909 130 = true := Eq.refl true
theorem clean01_vst_chk_493 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 51397 113 = true := Eq.refl true
theorem clean01_vst_chk_497 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 51868 135 = true := Eq.refl true
theorem clean01_vst_chk_501 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 52417 133 = true := Eq.refl true
theorem clean01_vst_chk_505 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 52962 116 = true := Eq.refl true
theorem clean01_vst_chk_509 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 53501 131 = true := Eq.refl true
theorem clean01_vst_chk_513 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 54036 148 = true := Eq.refl true
theorem clean01_vst_chk_517 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 54601 137 = true := Eq.refl true
theorem clean01_vst_chk_521 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 55143 139 = true := Eq.refl true
theorem clean01_vst_chk_525 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 55695 129 = true := Eq.refl true
theorem clean01_vst_chk_529 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 56212 164 = true := Eq.refl true
theorem clean01_vst_chk_533 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 56716 128 = true := Eq.refl true
theorem clean01_vst_chk_537 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 57216 103 = true := Eq.refl true
theorem clean01_vst_chk_541 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 57669 167 = true := Eq.refl true
theorem clean01_vst_chk_545 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 58207 149 = true := Eq.refl true
theorem clean01_vst_chk_549 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 58782 122 = true := Eq.refl true
theorem clean01_vst_chk_553 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 59320 123 = true := Eq.refl true
theorem clean01_vst_chk_557 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 59849 105 = true := Eq.refl true
theorem clean01_vst_chk_561 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 60377 192 = true := Eq.refl true
theorem clean01_vst_chk_565 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 61014 122 = true := Eq.refl true
theorem clean01_vst_chk_569 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 61520 132 = true := Eq.refl true
theorem clean01_vst_chk_573 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 62076 149 = true := Eq.refl true
theorem clean01_vst_chk_577 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 62607 138 = true := Eq.refl true
theorem clean01_vst_chk_581 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 63124 111 = true := Eq.refl true
theorem clean01_vst_chk_585 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 63590 153 = true := Eq.refl true
theorem clean01_vst_chk_589 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 64136 122 = true := Eq.refl true
theorem clean01_vst_chk_593 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 64634 117 = true := Eq.refl true
theorem clean01_vst_chk_597 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 65111 118 = true := Eq.refl true
theorem clean01_vst_chk_601 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 65627 126 = true := Eq.refl true
theorem clean01_vst_chk_605 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 66125 114 = true := Eq.refl true
theorem clean01_vst_chk_609 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 66603 129 = true := Eq.refl true
theorem clean01_vst_chk_613 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 67109 124 = true := Eq.refl true
theorem clean01_vst_chk_617 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 67613 135 = true := Eq.refl true
theorem clean01_vst_chk_621 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 68152 150 = true := Eq.refl true
theorem clean01_vst_chk_625 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 68678 125 = true := Eq.refl true
theorem clean01_vst_chk_629 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 69189 167 = true := Eq.refl true
theorem clean01_vst_chk_633 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 69776 135 = true := Eq.refl true
theorem clean01_vst_chk_637 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 70323 154 = true := Eq.refl true
theorem clean01_vst_chk_641 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 70902 116 = true := Eq.refl true
theorem clean01_vst_chk_645 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 71381 131 = true := Eq.refl true
theorem clean01_vst_chk_649 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 71893 147 = true := Eq.refl true
theorem clean01_vst_chk_653 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 72454 136 = true := Eq.refl true
theorem clean01_vst_chk_657 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 73004 146 = true := Eq.refl true
theorem clean01_vst_chk_661 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 73525 124 = true := Eq.refl true
theorem clean01_vst_chk_665 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 74063 156 = true := Eq.refl true
theorem clean01_vst_chk_669 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 74616 156 = true := Eq.refl true
theorem clean01_vst_chk_673 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 75210 143 = true := Eq.refl true
theorem clean01_vst_chk_677 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 75764 131 = true := Eq.refl true
theorem clean01_vst_chk_681 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 76274 168 = true := Eq.refl true
theorem clean01_vst_chk_685 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 76859 130 = true := Eq.refl true
theorem clean01_vst_chk_689 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 77430 142 = true := Eq.refl true
theorem clean01_vst_chk_693 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 77957 124 = true := Eq.refl true
theorem clean01_vst_chk_697 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 78478 142 = true := Eq.refl true
theorem clean01_vst_chk_701 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 79002 137 = true := Eq.refl true
theorem clean01_vst_chk_705 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 79535 136 = true := Eq.refl true
theorem clean01_vst_chk_709 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 80106 144 = true := Eq.refl true
theorem clean01_vst_chk_713 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 80661 143 = true := Eq.refl true
theorem clean01_vst_chk_717 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 81217 130 = true := Eq.refl true
theorem clean01_vst_chk_721 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 81785 156 = true := Eq.refl true
theorem clean01_vst_chk_725 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 82356 159 = true := Eq.refl true
theorem clean01_vst_chk_729 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 82972 180 = true := Eq.refl true
theorem clean01_vst_chk_733 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 83574 134 = true := Eq.refl true
theorem clean01_vst_chk_737 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 84117 135 = true := Eq.refl true
theorem clean01_vst_chk_741 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 84642 138 = true := Eq.refl true
theorem clean01_vst_chk_745 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 85223 128 = true := Eq.refl true
theorem clean01_vst_chk_749 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 85879 183 = true := Eq.refl true
theorem clean01_vst_chk_753 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 86505 142 = true := Eq.refl true
theorem clean01_vst_chk_757 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 87083 142 = true := Eq.refl true
theorem clean01_vst_chk_761 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 87657 146 = true := Eq.refl true
theorem clean01_vst_chk_765 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 88230 141 = true := Eq.refl true
theorem clean01_vst_chk_769 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 88833 154 = true := Eq.refl true
theorem clean01_vst_chk_773 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 89410 134 = true := Eq.refl true
theorem clean01_vst_chk_777 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 89960 160 = true := Eq.refl true
theorem clean01_vst_chk_781 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 90561 135 = true := Eq.refl true
theorem clean01_vst_chk_785 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 91149 155 = true := Eq.refl true
theorem clean01_vst_chk_789 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 91726 147 = true := Eq.refl true
theorem clean01_vst_chk_793 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 92282 145 = true := Eq.refl true
theorem clean01_vst_chk_797 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 92855 135 = true := Eq.refl true
theorem clean01_vst_chk_801 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 93431 150 = true := Eq.refl true
theorem clean01_vst_chk_805 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 94027 147 = true := Eq.refl true
theorem clean01_vst_chk_809 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 94611 120 = true := Eq.refl true
theorem clean01_vst_chk_813 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 95189 148 = true := Eq.refl true
theorem clean01_vst_chk_817 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 95761 154 = true := Eq.refl true
theorem clean01_vst_chk_821 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 96313 138 = true := Eq.refl true
theorem clean01_vst_chk_825 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 97000 148 = true := Eq.refl true
theorem clean01_vst_chk_829 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 97569 163 = true := Eq.refl true
theorem clean01_vst_chk_833 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 98177 136 = true := Eq.refl true
theorem clean01_vst_chk_837 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 98844 133 = true := Eq.refl true
theorem clean01_vst_chk_841 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 99406 161 = true := Eq.refl true
theorem clean01_vst_chk_845 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 100007 155 = true := Eq.refl true
theorem clean01_vst_chk_849 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 100573 106 = true := Eq.refl true
theorem clean01_vst_chk_853 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 101044 123 = true := Eq.refl true
theorem clean01_vst_chk_857 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 101518 184 = true := Eq.refl true
theorem clean01_vst_chk_861 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 102186 129 = true := Eq.refl true
theorem clean01_vst_chk_865 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 102714 167 = true := Eq.refl true
theorem clean01_vst_chk_869 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 103286 183 = true := Eq.refl true
theorem clean01_vst_chk_873 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 103873 142 = true := Eq.refl true
theorem clean01_vst_chk_877 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 104427 149 = true := Eq.refl true
theorem clean01_vst_chk_881 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 105047 140 = true := Eq.refl true
theorem clean01_vst_chk_885 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 105623 156 = true := Eq.refl true
theorem clean01_vst_chk_889 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 106216 142 = true := Eq.refl true
theorem clean01_vst_chk_893 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 106823 136 = true := Eq.refl true
theorem clean01_vst_chk_897 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 107375 159 = true := Eq.refl true
theorem clean01_vst_chk_901 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 107989 155 = true := Eq.refl true
theorem clean01_vst_chk_905 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 108578 156 = true := Eq.refl true
theorem clean01_vst_chk_909 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 109166 146 = true := Eq.refl true
theorem clean01_vst_chk_913 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 109738 170 = true := Eq.refl true
theorem clean01_vst_chk_917 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 110361 150 = true := Eq.refl true
theorem clean01_vst_chk_921 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 110950 140 = true := Eq.refl true
theorem clean01_vst_chk_925 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 111524 154 = true := Eq.refl true
theorem clean01_vst_chk_929 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 112122 155 = true := Eq.refl true
theorem clean01_vst_chk_933 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 112676 135 = true := Eq.refl true
theorem clean01_vst_chk_937 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 113240 138 = true := Eq.refl true
theorem clean01_vst_chk_941 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 113816 145 = true := Eq.refl true
theorem clean01_vst_chk_945 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 114402 169 = true := Eq.refl true
theorem clean01_vst_chk_949 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 115001 139 = true := Eq.refl true
theorem clean01_vst_chk_953 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 115581 203 = true := Eq.refl true
theorem clean01_vst_chk_957 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 116184 123 = true := Eq.refl true
theorem clean01_vst_chk_961 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 116809 137 = true := Eq.refl true
theorem clean01_vst_chk_965 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 117422 240 = true := Eq.refl true
theorem clean01_vst_chk_969 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 118114 110 = true := Eq.refl true
theorem clean01_vst_chk_973 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 118658 149 = true := Eq.refl true
theorem clean01_vst_chk_977 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 119271 291 = true := Eq.refl true
theorem clean01_vst_chk_981 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 120091 211 = true := Eq.refl true
theorem clean01_vst_chk_985 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 120778 174 = true := Eq.refl true
theorem clean01_vst_chk_989 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 121461 174 = true := Eq.refl true
theorem clean01_vst_chk_993 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 122282 197 = true := Eq.refl true
theorem clean01_pe_chk_1 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 135 107 = true := Eq.refl true
theorem clean01_pe_chk_5 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 577 121 = true := Eq.refl true
theorem clean01_pe_chk_9 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1023 119 = true := Eq.refl true
theorem clean01_pe_chk_13 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1392 87 = true := Eq.refl true
theorem clean01_pe_chk_17 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1770 92 = true := Eq.refl true
theorem clean01_pe_chk_21 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2130 74 = true := Eq.refl true
theorem clean01_pe_chk_25 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2458 87 = true := Eq.refl true
theorem clean01_pe_chk_29 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2796 96 = true := Eq.refl true
theorem clean01_pe_chk_33 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 3183 106 = true := Eq.refl true
theorem clean01_pe_chk_37 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 3797 112 = true := Eq.refl true
theorem clean01_pe_chk_41 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 4220 75 = true := Eq.refl true
theorem clean01_pe_chk_45 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 4588 90 = true := Eq.refl true
theorem clean01_pe_chk_49 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 5014 166 = true := Eq.refl true
theorem clean01_pe_chk_53 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 5500 116 = true := Eq.refl true
theorem clean01_pe_chk_57 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 5924 90 = true := Eq.refl true
theorem clean01_pe_chk_61 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 6293 120 = true := Eq.refl true
theorem clean01_pe_chk_65 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 6841 113 = true := Eq.refl true
theorem clean01_pe_chk_69 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 7235 92 = true := Eq.refl true
theorem clean01_pe_chk_73 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 7644 171 = true := Eq.refl true
theorem clean01_pe_chk_77 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8173 85 = true := Eq.refl true
theorem clean01_pe_chk_81 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8518 85 = true := Eq.refl true
theorem clean01_pe_chk_85 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8803 107 = true := Eq.refl true
theorem clean01_pe_chk_89 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9252 91 = true := Eq.refl true
theorem clean01_pe_chk_93 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9557 59 = true := Eq.refl true
theorem clean01_pe_chk_97 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9794 68 = true := Eq.refl true
theorem clean01_pe_chk_101 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 10095 123 = true := Eq.refl true
theorem clean01_pe_chk_105 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 10639 113 = true := Eq.refl true
theorem clean01_pe_chk_109 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 11054 140 = true := Eq.refl true
theorem clean01_pe_chk_113 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 11528 68 = true := Eq.refl true
theorem clean01_pe_chk_117 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 12027 113 = true := Eq.refl true
theorem clean01_pe_chk_121 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 12389 157 = true := Eq.refl true
theorem clean01_pe_chk_125 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 12920 85 = true := Eq.refl true
theorem clean01_pe_chk_129 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 13292 167 = true := Eq.refl true
theorem clean01_pe_chk_133 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 13989 130 = true := Eq.refl true
theorem clean01_pe_chk_137 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 14590 95 = true := Eq.refl true
theorem clean01_pe_chk_141 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 14933 65 = true := Eq.refl true
theorem clean01_pe_chk_145 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 15208 113 = true := Eq.refl true
theorem clean01_pe_chk_149 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 15757 101 = true := Eq.refl true
theorem clean01_pe_chk_153 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16122 79 = true := Eq.refl true
theorem clean01_pe_chk_157 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16483 133 = true := Eq.refl true
theorem clean01_pe_chk_161 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16881 67 = true := Eq.refl true
theorem clean01_pe_chk_165 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17200 78 = true := Eq.refl true
theorem clean01_pe_chk_169 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17512 68 = true := Eq.refl true
theorem clean01_pe_chk_173 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17763 52 = true := Eq.refl true
theorem clean01_pe_chk_177 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17990 61 = true := Eq.refl true
theorem clean01_pe_chk_181 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18333 78 = true := Eq.refl true
theorem clean01_pe_chk_185 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18633 66 = true := Eq.refl true
theorem clean01_pe_chk_189 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18860 53 = true := Eq.refl true
theorem clean01_pe_chk_193 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19085 55 = true := Eq.refl true
theorem clean01_pe_chk_197 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19374 132 = true := Eq.refl true
theorem clean01_pe_chk_201 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19769 66 = true := Eq.refl true
theorem clean01_pe_chk_205 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 20018 59 = true := Eq.refl true
theorem clean01_pe_chk_209 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 20285 74 = true := Eq.refl true
theorem clean01_pe_chk_213 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 20766 146 = true := Eq.refl true
theorem clean01_pe_chk_217 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21226 105 = true := Eq.refl true
theorem clean01_pe_chk_221 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21636 51 = true := Eq.refl true
theorem clean01_pe_chk_225 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21868 56 = true := Eq.refl true
theorem clean01_pe_chk_229 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22098 38 = true := Eq.refl true
theorem clean01_pe_chk_233 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22286 57 = true := Eq.refl true
theorem clean01_pe_chk_237 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22764 121 = true := Eq.refl true
theorem clean01_pe_chk_241 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 23281 104 = true := Eq.refl true
theorem clean01_pe_chk_245 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 23612 60 = true := Eq.refl true
theorem clean01_pe_chk_249 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 24066 102 = true := Eq.refl true
theorem clean01_pe_chk_253 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 24501 156 = true := Eq.refl true
theorem clean01_pe_chk_257 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 24966 131 = true := Eq.refl true
theorem clean01_pe_chk_261 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25377 79 = true := Eq.refl true
theorem clean01_pe_chk_265 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25705 113 = true := Eq.refl true
theorem clean01_pe_chk_269 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26066 65 = true := Eq.refl true
theorem clean01_pe_chk_273 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26293 46 = true := Eq.refl true
theorem clean01_pe_chk_277 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26672 120 = true := Eq.refl true
theorem clean01_pe_chk_281 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27064 87 = true := Eq.refl true
theorem clean01_pe_chk_285 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27423 89 = true := Eq.refl true
theorem clean01_pe_chk_289 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27729 55 = true := Eq.refl true
theorem clean01_pe_chk_293 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 28098 79 = true := Eq.refl true
theorem clean01_pe_chk_297 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 28571 82 = true := Eq.refl true
theorem clean01_pe_chk_301 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 28981 96 = true := Eq.refl true
theorem clean01_pe_chk_305 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29295 53 = true := Eq.refl true
theorem clean01_pe_chk_309 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29634 106 = true := Eq.refl true
theorem clean01_pe_chk_313 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29937 71 = true := Eq.refl true
theorem clean01_pe_chk_317 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30255 64 = true := Eq.refl true
theorem clean01_pe_chk_321 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30502 83 = true := Eq.refl true
theorem clean01_pe_chk_325 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30798 79 = true := Eq.refl true
theorem clean01_pe_chk_329 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31067 62 = true := Eq.refl true
theorem clean01_pe_chk_333 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31409 60 = true := Eq.refl true
theorem clean01_pe_chk_337 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31776 76 = true := Eq.refl true
theorem clean01_pe_chk_341 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 32095 135 = true := Eq.refl true
theorem clean01_pe_chk_345 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 32502 72 = true := Eq.refl true
theorem clean01_pe_chk_349 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 32895 66 = true := Eq.refl true
theorem clean01_pe_chk_353 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33250 74 = true := Eq.refl true
theorem clean01_pe_chk_357 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33576 113 = true := Eq.refl true
theorem clean01_pe_chk_361 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33977 70 = true := Eq.refl true
theorem clean01_pe_chk_365 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34325 84 = true := Eq.refl true
theorem clean01_pe_chk_369 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34716 97 = true := Eq.refl true
theorem clean01_pe_chk_373 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35092 112 = true := Eq.refl true
theorem clean01_pe_chk_377 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35442 85 = true := Eq.refl true
theorem clean01_pe_chk_381 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35804 65 = true := Eq.refl true
theorem clean01_pe_chk_385 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36094 152 = true := Eq.refl true
theorem clean01_pe_chk_389 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36487 68 = true := Eq.refl true
theorem clean01_pe_chk_393 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36787 67 = true := Eq.refl true
theorem clean01_pe_chk_397 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 37014 75 = true := Eq.refl true
theorem clean01_pe_chk_401 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 37558 147 = true := Eq.refl true
theorem clean01_pe_chk_405 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 38089 76 = true := Eq.refl true
theorem clean01_pe_chk_409 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 38390 121 = true := Eq.refl true
theorem clean01_pe_chk_413 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 38836 84 = true := Eq.refl true
theorem clean01_pe_chk_417 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 39257 92 = true := Eq.refl true
theorem clean01_pe_chk_421 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 39616 153 = true := Eq.refl true
theorem clean01_pe_chk_425 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 40008 68 = true := Eq.refl true
theorem clean01_pe_chk_429 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 40363 108 = true := Eq.refl true
theorem clean01_pe_chk_433 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 40851 94 = true := Eq.refl true
theorem clean01_pe_chk_437 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 41315 105 = true := Eq.refl true
theorem clean01_pe_chk_441 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 41716 91 = true := Eq.refl true
theorem clean01_pe_chk_445 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42135 86 = true := Eq.refl true
theorem clean01_pe_chk_449 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42435 70 = true := Eq.refl true
theorem clean01_pe_chk_453 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42840 87 = true := Eq.refl true
theorem clean01_pe_chk_457 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43208 100 = true := Eq.refl true
theorem clean01_pe_chk_461 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43556 68 = true := Eq.refl true
theorem clean01_pe_chk_465 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43944 70 = true := Eq.refl true
theorem clean01_pe_chk_469 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44314 66 = true := Eq.refl true
theorem clean01_pe_chk_473 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44658 106 = true := Eq.refl true
theorem clean01_pe_chk_477 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44994 74 = true := Eq.refl true
theorem clean01_pe_chk_481 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 45319 76 = true := Eq.refl true
theorem clean01_pe_chk_485 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 45736 117 = true := Eq.refl true
theorem clean01_pe_chk_489 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 46222 141 = true := Eq.refl true
theorem clean01_pe_chk_493 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 46635 89 = true := Eq.refl true
theorem clean01_pe_chk_497 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 47181 80 = true := Eq.refl true
theorem clean01_pe_chk_501 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 47501 176 = true := Eq.refl true
theorem clean01_pe_chk_505 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 47994 195 = true := Eq.refl true
theorem clean01_pe_chk_509 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 48771 161 = true := Eq.refl true
theorem clean01_node_chk_1 : checkRangeFast (clean01_checkNodeAll) 432 434 = true := Eq.refl true
theorem clean01_node_chk_5 : checkRangeFast (clean01_checkNodeAll) 2178 432 = true := Eq.refl true
theorem clean01_node_chk_9 : checkRangeFast (clean01_checkNodeAll) 3921 539 = true := Eq.refl true
theorem clean01_node_chk_13 : checkRangeFast (clean01_checkNodeAll) 5776 436 = true := Eq.refl true
theorem clean01_node_chk_17 : checkRangeFast (clean01_checkNodeAll) 8695 459 = true := Eq.refl true
theorem clean01_node_chk_21 : checkRangeFast (clean01_checkNodeAll) 10575 653 = true := Eq.refl true
theorem clean01_node_chk_25 : checkRangeFast (clean01_checkNodeAll) 13914 438 = true := Eq.refl true
theorem clean01_node_chk_29 : checkRangeFast (clean01_checkNodeAll) 17231 431 = true := Eq.refl true
theorem clean01_node_chk_33 : checkRangeFast (clean01_checkNodeAll) 18968 509 = true := Eq.refl true
theorem clean01_node_chk_37 : checkRangeFast (clean01_checkNodeAll) 23335 789 = true := Eq.refl true
theorem clean01_node_chk_41 : checkRangeFast (clean01_checkNodeAll) 26554 601 = true := Eq.refl true
theorem clean01_node_chk_45 : checkRangeFast (clean01_checkNodeAll) 30526 699 = true := Eq.refl true
theorem clean01_node_chk_49 : checkRangeFast (clean01_checkNodeAll) 34676 676 = true := Eq.refl true
theorem clean01_node_chk_53 : checkRangeFast (clean01_checkNodeAll) 38826 654 = true := Eq.refl true
theorem clean01_node_chk_57 : checkRangeFast (clean01_checkNodeAll) 43215 731 = true := Eq.refl true
theorem clean01_node_chk_61 : checkRangeFast (clean01_checkNodeAll) 47480 727 = true := Eq.refl true
theorem clean01_node_chk_65 : checkRangeFast (clean01_checkNodeAll) 51740 734 = true := Eq.refl true
theorem clean01_node_chk_69 : checkRangeFast (clean01_checkNodeAll) 55997 743 = true := Eq.refl true
theorem clean01_node_chk_73 : checkRangeFast (clean01_checkNodeAll) 60265 745 = true := Eq.refl true
theorem clean01_node_chk_77 : checkRangeFast (clean01_checkNodeAll) 64530 745 = true := Eq.refl true
theorem clean01_node_chk_81 : checkRangeFast (clean01_checkNodeAll) 68784 754 = true := Eq.refl true
theorem clean01_node_chk_85 : checkRangeFast (clean01_checkNodeAll) 73047 759 = true := Eq.refl true
theorem clean01_node_chk_89 : checkRangeFast (clean01_checkNodeAll) 77309 763 = true := Eq.refl true
theorem clean01_node_chk_93 : checkRangeFast (clean01_checkNodeAll) 81568 761 = true := Eq.refl true
theorem clean01_node_chk_97 : checkRangeFast (clean01_checkNodeAll) 85820 769 = true := Eq.refl true
theorem clean01_node_chk_101 : checkRangeFast (clean01_checkNodeAll) 90082 781 = true := Eq.refl true
theorem clean01_node_chk_105 : checkRangeFast (clean01_checkNodeAll) 94263 543 = true := Eq.refl true
theorem clean01_node_chk_109 : checkRangeFast (clean01_checkNodeAll) 98258 1001 = true := Eq.refl true
theorem clean01_node_chk_113 : checkRangeFast (clean01_checkNodeAll) 102456 707 = true := Eq.refl true
theorem clean01_node_chk_117 : checkRangeFast (clean01_checkNodeAll) 104603 1358 = true := Eq.refl true
theorem clean01_node_chk_121 : checkRangeFast (clean01_checkNodeAll) 108720 979 = true := Eq.refl true
theorem clean01_node_chk_125 : checkRangeFast (clean01_checkNodeAll) 112855 698 = true := Eq.refl true
theorem clean01_node_chk_129 : checkRangeFast (clean01_checkNodeAll) 117334 736 = true := Eq.refl true
theorem clean01_node_chk_133 : checkRangeFast (clean01_checkNodeAll) 121830 1136 = true := Eq.refl true
theorem clean01_node_chk_137 : checkRangeFast (clean01_checkNodeAll) 125704 763 = true := Eq.refl true
theorem clean01_node_chk_141 : checkRangeFast (clean01_checkNodeAll) 129743 819 = true := Eq.refl true
theorem clean01_node_chk_145 : checkRangeFast (clean01_checkNodeAll) 133811 696 = true := Eq.refl true
theorem clean01_node_chk_149 : checkRangeFast (clean01_checkNodeAll) 137966 698 = true := Eq.refl true
theorem clean01_node_chk_153 : checkRangeFast (clean01_checkNodeAll) 142582 820 = true := Eq.refl true
theorem clean01_node_chk_157 : checkRangeFast (clean01_checkNodeAll) 147162 827 = true := Eq.refl true
theorem clean01_node_chk_161 : checkRangeFast (clean01_checkNodeAll) 151691 848 = true := Eq.refl true
theorem clean01_node_chk_165 : checkRangeFast (clean01_checkNodeAll) 156277 1644 = true := Eq.refl true
theorem clean01_node_chk_169 : checkRangeFast (clean01_checkNodeAll) 160862 1933 = true := Eq.refl true
theorem clean01_node_chk_173 : checkRangeFast (clean01_checkNodeAll) 165711 1855 = true := Eq.refl true
theorem clean01_node_chk_177 : checkRangeFast (clean01_checkNodeAll) 171850 818 = true := Eq.refl true
theorem clean01_node_chk_181 : checkRangeFast (clean01_checkNodeAll) 176219 696 = true := Eq.refl true
theorem clean01_node_chk_185 : checkRangeFast (clean01_checkNodeAll) 180791 837 = true := Eq.refl true
theorem clean01_node_chk_189 : checkRangeFast (clean01_checkNodeAll) 185873 1456 = true := Eq.refl true
theorem clean01_node_chk_193 : checkRangeFast (clean01_checkNodeAll) 191581 1810 = true := Eq.refl true
theorem clean01_node_chk_197 : checkRangeFast (clean01_checkNodeAll) 197682 1022 = true := Eq.refl true
theorem clean01_node_chk_201 : checkRangeFast (clean01_checkNodeAll) 202993 1440 = true := Eq.refl true
theorem clean01_node_chk_205 : checkRangeFast (clean01_checkNodeAll) 208687 1407 = true := Eq.refl true
theorem clean01_node_chk_209 : checkRangeFast (clean01_checkNodeAll) 215608 2842 = true := Eq.refl true
theorem clean01_node_chk_213 : checkRangeFast (clean01_checkNodeAll) 223238 1272 = true := Eq.refl true
theorem clean01_node_chk_217 : checkRangeFast (clean01_checkNodeAll) 227810 477 = true := Eq.refl true
theorem clean01_node_chk_221 : checkRangeFast (clean01_checkNodeAll) 232161 1027 = true := Eq.refl true
theorem clean01_node_chk_225 : checkRangeFast (clean01_checkNodeAll) 237460 1840 = true := Eq.refl true
theorem clean01_node_chk_229 : checkRangeFast (clean01_checkNodeAll) 242254 1988 = true := Eq.refl true
theorem clean01_node_chk_233 : checkRangeFast (clean01_checkNodeAll) 249066 818 = true := Eq.refl true
theorem clean01_node_chk_237 : checkRangeFast (clean01_checkNodeAll) 253808 1002 = true := Eq.refl true
theorem clean01_node_chk_241 : checkRangeFast (clean01_checkNodeAll) 259097 2249 = true := Eq.refl true
theorem clean01_node_chk_245 : checkRangeFast (clean01_checkNodeAll) 263771 1586 = true := Eq.refl true
theorem clean01_node_chk_249 : checkRangeFast (clean01_checkNodeAll) 268305 2052 = true := Eq.refl true
theorem clean01_node_chk_253 : checkRangeFast (clean01_checkNodeAll) 274495 2774 = true := Eq.refl true
theorem clean01_node_chk_257 : checkRangeFast (clean01_checkNodeAll) 283262 1281 = true := Eq.refl true
theorem clean01_node_chk_261 : checkRangeFast (clean01_checkNodeAll) 290266 1817 = true := Eq.refl true
theorem clean01_node_chk_265 : checkRangeFast (clean01_checkNodeAll) 298196 2278 = true := Eq.refl true
theorem clean01_node_chk_269 : checkRangeFast (clean01_checkNodeAll) 306491 2381 = true := Eq.refl true
theorem clean01_node_chk_273 : checkRangeFast (clean01_checkNodeAll) 315113 2368 = true := Eq.refl true
theorem clean01_node_chk_277 : checkRangeFast (clean01_checkNodeAll) 323770 1856 = true := Eq.refl true
theorem clean01_node_chk_281 : checkRangeFast (clean01_checkNodeAll) 329756 708 = true := Eq.refl true
theorem clean01_node_chk_285 : checkRangeFast (clean01_checkNodeAll) 334722 856 = true := Eq.refl true
theorem clean01_node_chk_289 : checkRangeFast (clean01_checkNodeAll) 342584 1456 = true := Eq.refl true
theorem clean01_node_chk_293 : checkRangeFast (clean01_checkNodeAll) 351150 1473 = true := Eq.refl true
theorem clean01_node_chk_297 : checkRangeFast (clean01_checkNodeAll) 357171 2541 = true := Eq.refl true
theorem clean01_node_chk_301 : checkRangeFast (clean01_checkNodeAll) 367378 2306 = true := Eq.refl true
theorem clean01_node_chk_305 : checkRangeFast (clean01_checkNodeAll) 377301 2987 = true := Eq.refl true
theorem clean01_node_chk_309 : checkRangeFast (clean01_checkNodeAll) 387958 2367 = true := Eq.refl true
theorem clean01_node_chk_313 : checkRangeFast (clean01_checkNodeAll) 398385 2660 = true := Eq.refl true
theorem clean01_node_chk_317 : checkRangeFast (clean01_checkNodeAll) 408756 2585 = true := Eq.refl true
theorem clean01_node_chk_321 : checkRangeFast (clean01_checkNodeAll) 419476 2367 = true := Eq.refl true
theorem clean01_node_chk_325 : checkRangeFast (clean01_checkNodeAll) 429571 2938 = true := Eq.refl true
theorem clean01_node_chk_329 : checkRangeFast (clean01_checkNodeAll) 440295 2367 = true := Eq.refl true
theorem clean01_node_chk_333 : checkRangeFast (clean01_checkNodeAll) 450480 2992 = true := Eq.refl true
theorem clean01_node_chk_337 : checkRangeFast (clean01_checkNodeAll) 461287 2411 = true := Eq.refl true
theorem clean01_node_chk_341 : checkRangeFast (clean01_checkNodeAll) 471397 2792 = true := Eq.refl true
theorem clean01_node_chk_345 : checkRangeFast (clean01_checkNodeAll) 482198 2669 = true := Eq.refl true
theorem clean01_node_chk_349 : checkRangeFast (clean01_checkNodeAll) 492923 2947 = true := Eq.refl true
theorem clean01_node_chk_353 : checkRangeFast (clean01_checkNodeAll) 504140 2674 = true := Eq.refl true
theorem clean01_node_chk_357 : checkRangeFast (clean01_checkNodeAll) 514886 2992 = true := Eq.refl true
theorem clean01_node_chk_361 : checkRangeFast (clean01_checkNodeAll) 526218 2613 = true := Eq.refl true
theorem clean01_node_chk_365 : checkRangeFast (clean01_checkNodeAll) 537171 2674 = true := Eq.refl true
theorem clean01_node_chk_369 : checkRangeFast (clean01_checkNodeAll) 548247 2931 = true := Eq.refl true
theorem clean01_node_chk_373 : checkRangeFast (clean01_checkNodeAll) 559637 2863 = true := Eq.refl true
theorem clean01_node_chk_377 : checkRangeFast (clean01_checkNodeAll) 571218 2889 = true := Eq.refl true
theorem clean01_node_chk_381 : checkRangeFast (clean01_checkNodeAll) 582850 2991 = true := Eq.refl true
theorem clean01_node_chk_385 : checkRangeFast (clean01_checkNodeAll) 594556 2912 = true := Eq.refl true
theorem clean01_node_chk_389 : checkRangeFast (clean01_checkNodeAll) 606172 2912 = true := Eq.refl true
theorem clean01_node_chk_393 : checkRangeFast (clean01_checkNodeAll) 617899 2991 = true := Eq.refl true
theorem clean01_vext_chk_1 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 92 38 = true := Eq.refl true
theorem clean01_vext_chk_5 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 273 43 = true := Eq.refl true
theorem clean01_vext_chk_9 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 624 135 = true := Eq.refl true
theorem clean01_vext_chk_13 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 1272 108 = true := Eq.refl true
theorem clean01_vext_chk_17 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 1730 182 = true := Eq.refl true
theorem clean01_vext_chk_21 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 2234 86 = true := Eq.refl true
theorem clean01_vext_chk_25 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 2565 89 = true := Eq.refl true
theorem clean01_vext_chk_29 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 3103 210 = true := Eq.refl true
theorem clean01_vext_chk_33 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 3602 98 = true := Eq.refl true
theorem clean01_vext_chk_37 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 3970 84 = true := Eq.refl true
theorem clean01_vext_chk_41 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 4798 212 = true := Eq.refl true
theorem clean01_vext_chk_45 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 5664 185 = true := Eq.refl true
theorem clean01_vext_chk_49 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 6484 205 = true := Eq.refl true
theorem clean01_vext_chk_53 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 7346 213 = true := Eq.refl true
theorem clean01_vext_chk_57 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 8215 206 = true := Eq.refl true
theorem clean01_vext_chk_61 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 9046 205 = true := Eq.refl true
theorem clean01_vext_chk_65 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 9856 197 = true := Eq.refl true
theorem clean01_vext_chk_69 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 10764 206 = true := Eq.refl true
theorem clean01_vext_chk_73 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 11576 179 = true := Eq.refl true
theorem clean01_vext_chk_77 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 13301 336 = true := Eq.refl true
theorem clean01_vext_chk_81 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 13843 84 = true := Eq.refl true
theorem clean01_vext_chk_85 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 14441 148 = true := Eq.refl true
theorem clean01_vext_chk_89 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 15214 126 = true := Eq.refl true
theorem clean01_vext_chk_93 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 15804 146 = true := Eq.refl true
theorem clean01_vext_chk_97 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 16378 79 = true := Eq.refl true
theorem clean01_vext_chk_101 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 16877 281 = true := Eq.refl true
theorem clean01_vext_chk_105 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 17856 148 = true := Eq.refl true
theorem clean01_vext_chk_109 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 18587 163 = true := Eq.refl true
theorem clean01_vext_chk_113 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 19273 131 = true := Eq.refl true
theorem clean01_vext_chk_117 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 19849 243 = true := Eq.refl true
theorem clean01_vext_chk_121 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 20860 240 = true := Eq.refl true
theorem clean01_vext_chk_125 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 21614 204 = true := Eq.refl true
theorem clean01_vext_chk_129 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 22457 163 = true := Eq.refl true
theorem clean01_vext_chk_133 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 23139 189 = true := Eq.refl true
theorem clean01_vext_chk_137 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 23899 204 = true := Eq.refl true
theorem clean01_vext_chk_141 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 25010 554 = true := Eq.refl true
theorem clean01_vext_chk_145 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 26371 136 = true := Eq.refl true
theorem clean01_vext_chk_149 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 27004 387 = true := Eq.refl true
theorem clean01_vext_chk_153 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 28012 155 = true := Eq.refl true
theorem clean01_vext_chk_157 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 28644 177 = true := Eq.refl true
theorem clean01_vext_chk_161 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 29596 259 = true := Eq.refl true
theorem clean01_vext_chk_165 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 30383 188 = true := Eq.refl true
theorem clean01_vext_chk_169 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 31240 281 = true := Eq.refl true
theorem clean01_vext_chk_173 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 32285 220 = true := Eq.refl true
theorem clean01_vext_chk_177 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 33054 145 = true := Eq.refl true
theorem clean01_vext_chk_181 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 33799 285 = true := Eq.refl true
theorem clean01_vext_chk_185 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 34718 214 = true := Eq.refl true
theorem clean01_vext_chk_189 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 35868 268 = true := Eq.refl true
theorem clean01_vext_chk_193 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 37054 224 = true := Eq.refl true
theorem clean01_vext_chk_197 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 37909 162 = true := Eq.refl true
theorem clean01_vext_chk_201 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 38591 232 = true := Eq.refl true
theorem clean01_vext_chk_205 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 39682 373 = true := Eq.refl true
theorem clean01_vext_chk_209 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 40643 209 = true := Eq.refl true
theorem clean01_vext_chk_213 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 41433 250 = true := Eq.refl true
theorem clean01_vext_chk_217 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 42580 164 = true := Eq.refl true
theorem clean01_vext_chk_221 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 43180 211 = true := Eq.refl true
theorem clean01_vext_chk_225 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 44218 200 = true := Eq.refl true
theorem clean01_vext_chk_229 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 45150 206 = true := Eq.refl true
theorem clean01_vext_chk_233 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 45792 120 = true := Eq.refl true
theorem clean01_vext_chk_237 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 46316 95 = true := Eq.refl true
theorem clean01_vext_chk_241 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 46725 124 = true := Eq.refl true
theorem clean01_vext_chk_245 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 47522 247 = true := Eq.refl true
theorem clean01_vext_chk_249 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 48551 358 = true := Eq.refl true
theorem clean01_vext_chk_253 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 49653 323 = true := Eq.refl true
theorem clean01_vext_chk_257 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 50763 241 = true := Eq.refl true
theorem clean01_vext_chk_261 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 51581 158 = true := Eq.refl true
theorem clean01_vext_chk_265 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 52272 269 = true := Eq.refl true
theorem clean01_vext_chk_269 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 53471 419 = true := Eq.refl true
theorem clean01_vext_chk_273 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 54890 286 = true := Eq.refl true
theorem clean01_vext_chk_277 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 55949 209 = true := Eq.refl true
theorem clean01_vext_chk_281 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 56905 342 = true := Eq.refl true
theorem clean01_vext_chk_285 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 58158 197 = true := Eq.refl true
theorem clean01_vext_chk_289 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 59315 480 = true := Eq.refl true
theorem clean01_vext_chk_293 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 60918 272 = true := Eq.refl true
theorem clean01_vext_chk_297 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 61949 214 = true := Eq.refl true
theorem clean01_vext_chk_301 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 62964 316 = true := Eq.refl true
theorem clean01_vext_chk_305 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 64083 175 = true := Eq.refl true
theorem clean01_vext_chk_309 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 65027 306 = true := Eq.refl true
theorem clean01_vext_chk_313 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 66152 339 = true := Eq.refl true
theorem clean01_vext_chk_317 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 67528 216 = true := Eq.refl true
theorem clean01_vext_chk_321 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 68478 256 = true := Eq.refl true
theorem clean01_vext_chk_325 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 69672 311 = true := Eq.refl true
theorem clean01_vext_chk_329 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 70698 258 = true := Eq.refl true
theorem clean01_vext_chk_333 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 72139 285 = true := Eq.refl true
theorem clean01_vext_chk_337 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 73299 443 = true := Eq.refl true
theorem clean01_vext_chk_341 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 74917 226 = true := Eq.refl true
theorem clean01_vext_chk_345 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 76327 334 = true := Eq.refl true
theorem clean01_vext_chk_349 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 77746 416 = true := Eq.refl true
theorem clean01_vext_chk_353 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 79512 538 = true := Eq.refl true
theorem clean01_vext_chk_357 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 81420 427 = true := Eq.refl true
theorem clean01_vext_chk_361 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 82893 279 = true := Eq.refl true
theorem clean01_vext_chk_365 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 84519 578 = true := Eq.refl true
theorem clean01_vext_chk_369 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 86298 695 = true := Eq.refl true
theorem clean01_vext_chk_373 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 88426 343 = true := Eq.refl true
theorem clean01_vext_chk_377 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 90207 497 = true := Eq.refl true
theorem clean01_vext_chk_381 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 91991 353 = true := Eq.refl true
theorem clean01_vext_chk_385 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 93546 352 = true := Eq.refl true
theorem clean01_vext_chk_389 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 95215 328 = true := Eq.refl true
theorem clean01_vext_chk_393 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 96735 396 = true := Eq.refl true
theorem clean01_vext_chk_397 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 98815 502 = true := Eq.refl true
theorem clean01_vext_chk_401 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 100641 446 = true := Eq.refl true
theorem clean01_vext_chk_405 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 102149 559 = true := Eq.refl true
theorem clean01_vext_chk_409 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 103842 434 = true := Eq.refl true
theorem clean01_vext_chk_413 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 105600 639 = true := Eq.refl true
theorem clean01_vext_chk_417 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 108194 417 = true := Eq.refl true
theorem clean01_vext_chk_421 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 110071 660 = true := Eq.refl true
theorem clean01_vext_chk_425 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 111731 326 = true := Eq.refl true
theorem clean01_vext_chk_429 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 112850 242 = true := Eq.refl true
theorem clean01_vext_chk_433 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 113978 309 = true := Eq.refl true
theorem clean01_vext_chk_437 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 115900 859 = true := Eq.refl true
theorem clean01_vext_chk_441 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 119249 481 = true := Eq.refl true
theorem clean01_vext_chk_445 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 120935 426 = true := Eq.refl true
theorem clean01_init_chk_1 : checkRangeFast (clean01_checkInitOne) 10 10 = true := Eq.refl true
theorem clean01_init_chk_5 : checkRangeFast (clean01_checkInitOne) 50 10 = true := Eq.refl true
theorem clean01_init_chk_9 : checkRangeFast (clean01_checkInitOne) 90 10 = true := Eq.refl true
theorem clean01_init_chk_13 : checkRangeFast (clean01_checkInitOne) 130 10 = true := Eq.refl true
theorem clean01_init_chk_17 : checkRangeFast (clean01_checkInitOne) 170 10 = true := Eq.refl true
theorem clean01_init_chk_21 : checkRangeFast (clean01_checkInitOne) 210 10 = true := Eq.refl true
theorem clean01_init_chk_25 : checkRangeFast (clean01_checkInitOne) 247 9 = true := Eq.refl true
theorem clean01_edge_chk_1 : checkRangeFast (clean01_checkEdgeOne) 80 80 = true := Eq.refl true
theorem clean01_edge_chk_5 : checkRangeFast (clean01_checkEdgeOne) 400 80 = true := Eq.refl true
private theorem clean01_edge_chk_9_a : checkRangeFast (clean01_checkEdgeOne) 720 20 = true := Eq.refl true
private theorem clean01_edge_chk_9_b : checkRangeFast (clean01_checkEdgeOne) 740 20 = true := Eq.refl true
private theorem clean01_edge_chk_9_c : checkRangeFast (clean01_checkEdgeOne) 760 20 = true := Eq.refl true
private theorem clean01_edge_chk_9_d1 : checkRangeFast (clean01_checkEdgeOne) 780 5 = true := Eq.refl true
private theorem clean01_edge_chk_9_d2 : checkRangeFast (clean01_checkEdgeOne) 785 5 = true := Eq.refl true
private theorem clean01_edge_chk_9_d3 : checkRangeFast (clean01_checkEdgeOne) 790 5 = true := Eq.refl true
private theorem clean01_edge_chk_9_d4_0 : checkRangeFast (clean01_checkEdgeOne) 795 1 = true := Eq.refl true
private theorem clean01_edge_chk_9_d4_1 : checkRangeFast (clean01_checkEdgeOne) 796 1 = true := Eq.refl true
private theorem clean01_edge_chk_9_d4_2 : checkRangeFast (clean01_checkEdgeOne) 797 1 = true := Eq.refl true
private theorem clean01_edge_chk_9_d4_3 : checkRangeFast (clean01_checkEdgeOne) 798 1 = true := Eq.refl true
private theorem clean01_edge_chk_9_d4_4 : checkRangeFast (clean01_checkEdgeOne) 799 1 = true := Eq.refl true
private theorem clean01_edge_chk_9_d4_03 : checkRangeFast (clean01_checkEdgeOne) 795 4 = true :=
  checkRangeFast_quad clean01_edge_chk_9_d4_0 clean01_edge_chk_9_d4_1 clean01_edge_chk_9_d4_2 clean01_edge_chk_9_d4_3 rfl rfl rfl rfl
private theorem checkRangeFast_pair {f : Nat → Bool} {s s2 a b total : Nat}
    (h1 : checkRangeFast f s a = true)
    (h2 : checkRangeFast f s2 b = true)
    (hs2 : s + a = s2) (htot : a + b = total) :
    checkRangeFast f s total = true := by
  subst hs2 htot
  exact checkRangeFast_append h1 h2

private theorem clean01_edge_chk_9_d4 : checkRangeFast (clean01_checkEdgeOne) 795 5 = true :=
  checkRangeFast_pair clean01_edge_chk_9_d4_03 clean01_edge_chk_9_d4_4 rfl rfl
private theorem clean01_edge_chk_9_d : checkRangeFast (clean01_checkEdgeOne) 780 20 = true :=
  checkRangeFast_quad clean01_edge_chk_9_d1 clean01_edge_chk_9_d2 clean01_edge_chk_9_d3 clean01_edge_chk_9_d4 rfl rfl rfl rfl
theorem clean01_edge_chk_9 : checkRangeFast (clean01_checkEdgeOne) 720 80 = true :=
  checkRangeFast_quad clean01_edge_chk_9_a clean01_edge_chk_9_b clean01_edge_chk_9_c clean01_edge_chk_9_d rfl rfl rfl rfl
private theorem clean01_edge_chk_13_a : checkRangeFast (clean01_checkEdgeOne) 1040 20 = true := Eq.refl true
private theorem clean01_edge_chk_13_b : checkRangeFast (clean01_checkEdgeOne) 1060 20 = true := Eq.refl true
private theorem clean01_edge_chk_13_c : checkRangeFast (clean01_checkEdgeOne) 1080 20 = true := Eq.refl true
private theorem clean01_edge_chk_13_d : checkRangeFast (clean01_checkEdgeOne) 1100 20 = true := Eq.refl true
theorem clean01_edge_chk_13 : checkRangeFast (clean01_checkEdgeOne) 1040 80 = true :=
  checkRangeFast_quad clean01_edge_chk_13_a clean01_edge_chk_13_b clean01_edge_chk_13_c clean01_edge_chk_13_d rfl rfl rfl rfl
theorem clean01_edge_chk_17 : checkRangeFast (clean01_checkEdgeOne) 1360 80 = true := Eq.refl true
theorem clean01_edge_chk_21 : checkRangeFast (clean01_checkEdgeOne) 1680 80 = true := Eq.refl true
theorem clean01_edge_chk_25 : checkRangeFast (clean01_checkEdgeOne) 2000 80 = true := Eq.refl true
theorem clean01_edge_chk_29 : checkRangeFast (clean01_checkEdgeOne) 2320 80 = true := Eq.refl true
theorem clean01_edge_chk_33 : checkRangeFast (clean01_checkEdgeOne) 2638 79 = true := Eq.refl true
theorem clean01_edge_chk_37 : checkRangeFast (clean01_checkEdgeOne) 2954 79 = true := Eq.refl true
theorem clean01_edge_chk_41 : checkRangeFast (clean01_checkEdgeOne) 3270 79 = true := Eq.refl true
private theorem clean01_edge_chk_45_a : checkRangeFast (clean01_checkEdgeOne) 3586 20 = true := Eq.refl true
private theorem clean01_edge_chk_45_b : checkRangeFast (clean01_checkEdgeOne) 3606 20 = true := Eq.refl true
private theorem clean01_edge_chk_45_c : checkRangeFast (clean01_checkEdgeOne) 3626 20 = true := Eq.refl true
private theorem clean01_edge_chk_45_d : checkRangeFast (clean01_checkEdgeOne) 3646 19 = true := Eq.refl true
theorem clean01_edge_chk_45 : checkRangeFast (clean01_checkEdgeOne) 3586 79 = true :=
  checkRangeFast_quad clean01_edge_chk_45_a clean01_edge_chk_45_b clean01_edge_chk_45_c clean01_edge_chk_45_d rfl rfl rfl rfl
theorem clean01_edge_chk_49 : checkRangeFast (clean01_checkEdgeOne) 3902 79 = true := Eq.refl true
theorem clean01_edge_chk_53 : checkRangeFast (clean01_checkEdgeOne) 4218 79 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleClean01
