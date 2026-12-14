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

theorem clean01_outPool_chk_2 : checkRangeFast (clean01_checkOutPoolOne) 464 232 = true := Eq.refl true
theorem clean01_outPool_chk_6 : checkRangeFast (clean01_checkOutPoolOne) 1392 232 = true := Eq.refl true
theorem clean01_outPool_chk_10 : checkRangeFast (clean01_checkOutPoolOne) 2320 231 = true := Eq.refl true
theorem clean01_exttbl_chk_2 : checkRangeFast (clean01_checkExtTblRow) 32 16 = true := Eq.refl true
theorem clean01_gMeta_chk_2 : checkRangeFast (clean01_checkGMetaOne) 1072 535 = true := Eq.refl true
theorem clean01_gMeta_chk_6 : checkRangeFast (clean01_checkGMetaOne) 3212 535 = true := Eq.refl true
theorem clean01_gTrans_chk_2 : checkRangeFast (clean01_checkGTransOne) 780 390 = true := Eq.refl true
theorem clean01_gTrans_chk_6 : checkRangeFast (clean01_checkGTransOne) 2337 389 = true := Eq.refl true
theorem clean01_gTrans_chk_10 : checkRangeFast (clean01_checkGTransOne) 3893 389 = true := Eq.refl true
theorem clean01_tgt_chk_2 : checkRangeFast (clean01_checkTgtOne) 1072 535 = true := Eq.refl true
private theorem clean01_tgt_chk_6_a : checkRangeFast (clean01_checkTgtOne) 3212 134 = true := Eq.refl true
private theorem clean01_tgt_chk_6_b : checkRangeFast (clean01_checkTgtOne) 3346 134 = true := Eq.refl true
private theorem clean01_tgt_chk_6_c : checkRangeFast (clean01_checkTgtOne) 3480 134 = true := Eq.refl true
private theorem clean01_tgt_chk_6_d : checkRangeFast (clean01_checkTgtOne) 3614 133 = true := Eq.refl true
theorem clean01_tgt_chk_6 : checkRangeFast (clean01_checkTgtOne) 3212 535 = true :=
  checkRangeFast_quad clean01_tgt_chk_6_a clean01_tgt_chk_6_b clean01_tgt_chk_6_c clean01_tgt_chk_6_d rfl rfl rfl rfl
theorem clean01_stbl_chk_2 : checkRangeFast (checkStepTblRow clean01_stMap clean01_rcps clean01_stepTbl clean01_Ns) 15 7 = true := Eq.refl true
theorem clean01_vst_chk_2 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 134 43 = true := Eq.refl true
theorem clean01_vst_chk_6 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 360 85 = true := Eq.refl true
theorem clean01_vst_chk_10 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 585 72 = true := Eq.refl true
theorem clean01_vst_chk_14 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 829 49 = true := Eq.refl true
theorem clean01_vst_chk_18 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1068 66 = true := Eq.refl true
theorem clean01_vst_chk_22 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1287 87 = true := Eq.refl true
theorem clean01_vst_chk_26 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1592 32 = true := Eq.refl true
theorem clean01_vst_chk_30 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1825 58 = true := Eq.refl true
theorem clean01_vst_chk_34 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2046 41 = true := Eq.refl true
theorem clean01_vst_chk_38 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2273 81 = true := Eq.refl true
theorem clean01_vst_chk_42 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2559 57 = true := Eq.refl true
theorem clean01_vst_chk_46 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2798 138 = true := Eq.refl true
theorem clean01_vst_chk_50 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3175 75 = true := Eq.refl true
theorem clean01_vst_chk_54 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3460 104 = true := Eq.refl true
theorem clean01_vst_chk_58 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3882 69 = true := Eq.refl true
theorem clean01_vst_chk_62 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4184 116 = true := Eq.refl true
theorem clean01_vst_chk_66 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4608 96 = true := Eq.refl true
theorem clean01_vst_chk_70 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4912 83 = true := Eq.refl true
theorem clean01_vst_chk_74 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 5407 93 = true := Eq.refl true
theorem clean01_vst_chk_78 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 5799 181 = true := Eq.refl true
theorem clean01_vst_chk_82 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 6340 142 = true := Eq.refl true
theorem clean01_vst_chk_86 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 6866 122 = true := Eq.refl true
theorem clean01_vst_chk_90 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 7363 97 = true := Eq.refl true
theorem clean01_vst_chk_94 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 7927 108 = true := Eq.refl true
theorem clean01_vst_chk_98 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 8421 134 = true := Eq.refl true
theorem clean01_vst_chk_102 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 8905 168 = true := Eq.refl true
theorem clean01_vst_chk_106 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 9443 138 = true := Eq.refl true
theorem clean01_vst_chk_110 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 9958 150 = true := Eq.refl true
theorem clean01_vst_chk_114 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 10413 63 = true := Eq.refl true
theorem clean01_vst_chk_118 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 10821 99 = true := Eq.refl true
theorem clean01_vst_chk_122 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 11292 113 = true := Eq.refl true
theorem clean01_vst_chk_126 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 11845 124 = true := Eq.refl true
theorem clean01_vst_chk_130 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 12369 139 = true := Eq.refl true
theorem clean01_vst_chk_134 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 12900 119 = true := Eq.refl true
theorem clean01_vst_chk_138 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13554 92 = true := Eq.refl true
theorem clean01_vst_chk_142 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13788 43 = true := Eq.refl true
theorem clean01_vst_chk_146 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13977 46 = true := Eq.refl true
theorem clean01_vst_chk_150 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14207 80 = true := Eq.refl true
theorem clean01_vst_chk_154 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14476 106 = true := Eq.refl true
theorem clean01_vst_chk_158 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14804 49 = true := Eq.refl true
theorem clean01_vst_chk_162 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15110 61 = true := Eq.refl true
theorem clean01_vst_chk_166 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15450 97 = true := Eq.refl true
theorem clean01_vst_chk_170 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15814 103 = true := Eq.refl true
theorem clean01_vst_chk_174 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16262 129 = true := Eq.refl true
theorem clean01_vst_chk_178 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16574 53 = true := Eq.refl true
theorem clean01_vst_chk_182 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16833 93 = true := Eq.refl true
theorem clean01_vst_chk_186 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17123 124 = true := Eq.refl true
theorem clean01_vst_chk_190 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17490 122 = true := Eq.refl true
theorem clean01_vst_chk_194 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17848 109 = true := Eq.refl true
theorem clean01_vst_chk_198 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 18275 101 = true := Eq.refl true
theorem clean01_vst_chk_202 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 18699 128 = true := Eq.refl true
theorem clean01_vst_chk_206 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19135 102 = true := Eq.refl true
theorem clean01_vst_chk_210 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19512 90 = true := Eq.refl true
theorem clean01_vst_chk_214 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19832 81 = true := Eq.refl true
theorem clean01_vst_chk_218 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 20173 92 = true := Eq.refl true
theorem clean01_vst_chk_222 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 20574 90 = true := Eq.refl true
theorem clean01_vst_chk_226 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 20939 94 = true := Eq.refl true
theorem clean01_vst_chk_230 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 21348 106 = true := Eq.refl true
theorem clean01_vst_chk_234 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 21764 93 = true := Eq.refl true
theorem clean01_vst_chk_238 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 22175 143 = true := Eq.refl true
theorem clean01_vst_chk_242 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 22706 117 = true := Eq.refl true
theorem clean01_vst_chk_246 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 23210 112 = true := Eq.refl true
theorem clean01_vst_chk_250 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 23703 119 = true := Eq.refl true
theorem clean01_vst_chk_254 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 24188 137 = true := Eq.refl true
theorem clean01_vst_chk_258 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 24697 129 = true := Eq.refl true
theorem clean01_vst_chk_262 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 25199 103 = true := Eq.refl true
theorem clean01_vst_chk_266 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 25650 149 = true := Eq.refl true
theorem clean01_vst_chk_270 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 26173 99 = true := Eq.refl true
theorem clean01_vst_chk_274 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 26535 121 = true := Eq.refl true
theorem clean01_vst_chk_278 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 26950 93 = true := Eq.refl true
theorem clean01_vst_chk_282 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 27333 85 = true := Eq.refl true
theorem clean01_vst_chk_286 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 27728 85 = true := Eq.refl true
theorem clean01_vst_chk_290 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 28166 96 = true := Eq.refl true
theorem clean01_vst_chk_294 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 28650 100 = true := Eq.refl true
theorem clean01_vst_chk_298 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 29141 129 = true := Eq.refl true
theorem clean01_vst_chk_302 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 29628 106 = true := Eq.refl true
theorem clean01_vst_chk_306 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 30123 114 = true := Eq.refl true
theorem clean01_vst_chk_310 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 30617 114 = true := Eq.refl true
theorem clean01_vst_chk_314 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31018 86 = true := Eq.refl true
theorem clean01_vst_chk_318 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31329 81 = true := Eq.refl true
theorem clean01_vst_chk_322 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31721 95 = true := Eq.refl true
theorem clean01_vst_chk_326 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 32128 136 = true := Eq.refl true
theorem clean01_vst_chk_330 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 32567 145 = true := Eq.refl true
theorem clean01_vst_chk_334 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 33030 119 = true := Eq.refl true
theorem clean01_vst_chk_338 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 33478 78 = true := Eq.refl true
theorem clean01_vst_chk_342 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 33830 115 = true := Eq.refl true
theorem clean01_vst_chk_346 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 34261 125 = true := Eq.refl true
theorem clean01_vst_chk_350 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 34754 175 = true := Eq.refl true
theorem clean01_vst_chk_354 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 35254 132 = true := Eq.refl true
theorem clean01_vst_chk_358 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 35733 85 = true := Eq.refl true
theorem clean01_vst_chk_362 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 36209 159 = true := Eq.refl true
theorem clean01_vst_chk_366 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 36716 120 = true := Eq.refl true
theorem clean01_vst_chk_370 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 37215 93 = true := Eq.refl true
theorem clean01_vst_chk_374 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 37683 136 = true := Eq.refl true
theorem clean01_vst_chk_378 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 38202 138 = true := Eq.refl true
theorem clean01_vst_chk_382 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 38616 108 = true := Eq.refl true
theorem clean01_vst_chk_386 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 39048 125 = true := Eq.refl true
theorem clean01_vst_chk_390 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 39538 92 = true := Eq.refl true
theorem clean01_vst_chk_394 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 39979 91 = true := Eq.refl true
theorem clean01_vst_chk_398 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 40420 111 = true := Eq.refl true
theorem clean01_vst_chk_402 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 40897 114 = true := Eq.refl true
theorem clean01_vst_chk_406 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 41433 93 = true := Eq.refl true
theorem clean01_vst_chk_410 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 41914 109 = true := Eq.refl true
theorem clean01_vst_chk_414 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 42412 110 = true := Eq.refl true
theorem clean01_vst_chk_418 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 42816 101 = true := Eq.refl true
theorem clean01_vst_chk_422 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 43210 99 = true := Eq.refl true
theorem clean01_vst_chk_426 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 43641 83 = true := Eq.refl true
theorem clean01_vst_chk_430 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 44057 91 = true := Eq.refl true
theorem clean01_vst_chk_434 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 44499 95 = true := Eq.refl true
theorem clean01_vst_chk_438 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 44921 107 = true := Eq.refl true
theorem clean01_vst_chk_442 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 45307 133 = true := Eq.refl true
theorem clean01_vst_chk_446 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 45789 90 = true := Eq.refl true
theorem clean01_vst_chk_450 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 46260 106 = true := Eq.refl true
theorem clean01_vst_chk_454 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 46765 144 = true := Eq.refl true
theorem clean01_vst_chk_458 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 47212 106 = true := Eq.refl true
theorem clean01_vst_chk_462 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 47666 108 = true := Eq.refl true
theorem clean01_vst_chk_466 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 48102 109 = true := Eq.refl true
theorem clean01_vst_chk_470 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 48526 168 = true := Eq.refl true
theorem clean01_vst_chk_474 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 49009 83 = true := Eq.refl true
theorem clean01_vst_chk_478 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 49525 110 = true := Eq.refl true
theorem clean01_vst_chk_482 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 50028 105 = true := Eq.refl true
theorem clean01_vst_chk_486 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 50471 182 = true := Eq.refl true
theorem clean01_vst_chk_490 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 51039 91 = true := Eq.refl true
theorem clean01_vst_chk_494 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 51510 78 = true := Eq.refl true
theorem clean01_vst_chk_498 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 52003 166 = true := Eq.refl true
theorem clean01_vst_chk_502 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 52550 106 = true := Eq.refl true
theorem clean01_vst_chk_506 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 53078 160 = true := Eq.refl true
theorem clean01_vst_chk_510 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 53632 128 = true := Eq.refl true
theorem clean01_vst_chk_514 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 54184 142 = true := Eq.refl true
theorem clean01_vst_chk_518 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 54738 125 = true := Eq.refl true
theorem clean01_vst_chk_522 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 55282 133 = true := Eq.refl true
theorem clean01_vst_chk_526 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 55824 116 = true := Eq.refl true
theorem clean01_vst_chk_530 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 56376 127 = true := Eq.refl true
theorem clean01_vst_chk_534 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 56844 117 = true := Eq.refl true
theorem clean01_vst_chk_538 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 57319 141 = true := Eq.refl true
theorem clean01_vst_chk_542 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 57836 110 = true := Eq.refl true
theorem clean01_vst_chk_546 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 58356 148 = true := Eq.refl true
theorem clean01_vst_chk_550 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 58904 149 = true := Eq.refl true
theorem clean01_vst_chk_554 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 59443 111 = true := Eq.refl true
theorem clean01_vst_chk_558 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 59954 179 = true := Eq.refl true
theorem clean01_vst_chk_562 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 60569 147 = true := Eq.refl true
theorem clean01_vst_chk_566 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 61136 140 = true := Eq.refl true
theorem clean01_vst_chk_570 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 61652 135 = true := Eq.refl true
theorem clean01_vst_chk_574 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 62225 115 = true := Eq.refl true
theorem clean01_vst_chk_578 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 62745 123 = true := Eq.refl true
theorem clean01_vst_chk_582 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 63235 98 = true := Eq.refl true
theorem clean01_vst_chk_586 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 63743 116 = true := Eq.refl true
theorem clean01_vst_chk_590 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 64258 121 = true := Eq.refl true
theorem clean01_vst_chk_594 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 64751 139 = true := Eq.refl true
theorem clean01_vst_chk_598 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 65229 137 = true := Eq.refl true
theorem clean01_vst_chk_602 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 65753 142 = true := Eq.refl true
theorem clean01_vst_chk_606 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 66239 130 = true := Eq.refl true
theorem clean01_vst_chk_610 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 66732 132 = true := Eq.refl true
theorem clean01_vst_chk_614 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 67233 109 = true := Eq.refl true
theorem clean01_vst_chk_618 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 67748 119 = true := Eq.refl true
theorem clean01_vst_chk_622 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 68302 119 = true := Eq.refl true
theorem clean01_vst_chk_626 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 68803 134 = true := Eq.refl true
theorem clean01_vst_chk_630 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 69356 131 = true := Eq.refl true
theorem clean01_vst_chk_634 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 69911 141 = true := Eq.refl true
theorem clean01_vst_chk_638 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 70477 129 = true := Eq.refl true
theorem clean01_vst_chk_642 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 71018 123 = true := Eq.refl true
theorem clean01_vst_chk_646 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 71512 117 = true := Eq.refl true
theorem clean01_vst_chk_650 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 72040 126 = true := Eq.refl true
theorem clean01_vst_chk_654 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 72590 149 = true := Eq.refl true
theorem clean01_vst_chk_658 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 73150 132 = true := Eq.refl true
theorem clean01_vst_chk_662 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 73649 119 = true := Eq.refl true
theorem clean01_vst_chk_666 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 74219 126 = true := Eq.refl true
theorem clean01_vst_chk_670 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 74772 155 = true := Eq.refl true
theorem clean01_vst_chk_674 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 75353 140 = true := Eq.refl true
theorem clean01_vst_chk_678 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 75895 127 = true := Eq.refl true
theorem clean01_vst_chk_682 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 76442 111 = true := Eq.refl true
theorem clean01_vst_chk_686 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 76989 138 = true := Eq.refl true
theorem clean01_vst_chk_690 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 77572 118 = true := Eq.refl true
theorem clean01_vst_chk_694 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 78081 138 = true := Eq.refl true
theorem clean01_vst_chk_698 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 78620 107 = true := Eq.refl true
theorem clean01_vst_chk_702 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 79139 128 = true := Eq.refl true
theorem clean01_vst_chk_706 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 79671 158 = true := Eq.refl true
theorem clean01_vst_chk_710 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 80250 131 = true := Eq.refl true
theorem clean01_vst_chk_714 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 80804 137 = true := Eq.refl true
theorem clean01_vst_chk_718 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 81347 148 = true := Eq.refl true
theorem clean01_vst_chk_722 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 81941 137 = true := Eq.refl true
theorem clean01_vst_chk_726 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 82515 152 = true := Eq.refl true
theorem clean01_vst_chk_730 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 83152 132 = true := Eq.refl true
theorem clean01_vst_chk_734 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 83708 128 = true := Eq.refl true
theorem clean01_vst_chk_738 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 84252 122 = true := Eq.refl true
theorem clean01_vst_chk_742 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 84780 142 = true := Eq.refl true
theorem clean01_vst_chk_746 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 85351 182 = true := Eq.refl true
theorem clean01_vst_chk_750 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 86062 165 = true := Eq.refl true
theorem clean01_vst_chk_754 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 86647 157 = true := Eq.refl true
theorem clean01_vst_chk_758 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 87225 142 = true := Eq.refl true
theorem clean01_vst_chk_762 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 87803 136 = true := Eq.refl true
theorem clean01_vst_chk_766 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 88371 149 = true := Eq.refl true
theorem clean01_vst_chk_770 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 88987 137 = true := Eq.refl true
theorem clean01_vst_chk_774 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 89544 131 = true := Eq.refl true
theorem clean01_vst_chk_778 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 90120 168 = true := Eq.refl true
theorem clean01_vst_chk_782 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 90696 158 = true := Eq.refl true
theorem clean01_vst_chk_786 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 91304 138 = true := Eq.refl true
theorem clean01_vst_chk_790 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 91873 138 = true := Eq.refl true
theorem clean01_vst_chk_794 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 92427 144 = true := Eq.refl true
theorem clean01_vst_chk_798 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 92990 135 = true := Eq.refl true
theorem clean01_vst_chk_802 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 93581 147 = true := Eq.refl true
theorem clean01_vst_chk_806 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 94174 136 = true := Eq.refl true
theorem clean01_vst_chk_810 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 94731 182 = true := Eq.refl true
theorem clean01_vst_chk_814 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 95337 130 = true := Eq.refl true
theorem clean01_vst_chk_818 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 95915 128 = true := Eq.refl true
theorem clean01_vst_chk_822 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 96451 130 = true := Eq.refl true
theorem clean01_vst_chk_826 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 97148 147 = true := Eq.refl true
theorem clean01_vst_chk_830 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 97732 155 = true := Eq.refl true
theorem clean01_vst_chk_834 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 98313 180 = true := Eq.refl true
theorem clean01_vst_chk_838 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 98977 135 = true := Eq.refl true
theorem clean01_vst_chk_842 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 99567 142 = true := Eq.refl true
theorem clean01_vst_chk_846 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 100162 156 = true := Eq.refl true
theorem clean01_vst_chk_850 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 100679 130 = true := Eq.refl true
theorem clean01_vst_chk_854 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 101167 102 = true := Eq.refl true
theorem clean01_vst_chk_858 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 101702 207 = true := Eq.refl true
theorem clean01_vst_chk_862 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 102315 135 = true := Eq.refl true
theorem clean01_vst_chk_866 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 102881 130 = true := Eq.refl true
theorem clean01_vst_chk_870 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 103469 142 = true := Eq.refl true
theorem clean01_vst_chk_874 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 104015 139 = true := Eq.refl true
theorem clean01_vst_chk_878 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 104576 206 = true := Eq.refl true
theorem clean01_vst_chk_882 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 105187 143 = true := Eq.refl true
theorem clean01_vst_chk_886 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 105779 138 = true := Eq.refl true
theorem clean01_vst_chk_890 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 106358 186 = true := Eq.refl true
theorem clean01_vst_chk_894 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 106959 133 = true := Eq.refl true
theorem clean01_vst_chk_898 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 107534 168 = true := Eq.refl true
theorem clean01_vst_chk_902 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 108144 136 = true := Eq.refl true
theorem clean01_vst_chk_906 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 108734 144 = true := Eq.refl true
theorem clean01_vst_chk_910 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 109312 129 = true := Eq.refl true
theorem clean01_vst_chk_914 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 109908 161 = true := Eq.refl true
theorem clean01_vst_chk_918 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 110511 130 = true := Eq.refl true
theorem clean01_vst_chk_922 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 111090 142 = true := Eq.refl true
theorem clean01_vst_chk_926 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 111678 145 = true := Eq.refl true
theorem clean01_vst_chk_930 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 112277 150 = true := Eq.refl true
theorem clean01_vst_chk_934 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 112811 135 = true := Eq.refl true
theorem clean01_vst_chk_938 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 113378 144 = true := Eq.refl true
theorem clean01_vst_chk_942 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 113961 143 = true := Eq.refl true
theorem clean01_vst_chk_946 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 114571 140 = true := Eq.refl true
theorem clean01_vst_chk_950 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 115140 131 = true := Eq.refl true
theorem clean01_vst_chk_954 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 115784 127 = true := Eq.refl true
theorem clean01_vst_chk_958 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 116307 217 = true := Eq.refl true
theorem clean01_vst_chk_962 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 116946 152 = true := Eq.refl true
theorem clean01_vst_chk_966 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 117662 174 = true := Eq.refl true
theorem clean01_vst_chk_970 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 118224 163 = true := Eq.refl true
theorem clean01_vst_chk_974 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 118807 123 = true := Eq.refl true
theorem clean01_vst_chk_978 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 119562 179 = true := Eq.refl true
theorem clean01_vst_chk_982 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 120302 161 = true := Eq.refl true
theorem clean01_vst_chk_986 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 120952 156 = true := Eq.refl true
theorem clean01_vst_chk_990 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 121635 161 = true := Eq.refl true
theorem clean01_vst_chk_994 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 122479 217 = true := Eq.refl true
theorem clean01_pe_chk_2 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 242 116 = true := Eq.refl true
theorem clean01_pe_chk_6 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 698 117 = true := Eq.refl true
theorem clean01_pe_chk_10 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1142 79 = true := Eq.refl true
theorem clean01_pe_chk_14 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1479 84 = true := Eq.refl true
theorem clean01_pe_chk_18 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1862 98 = true := Eq.refl true
theorem clean01_pe_chk_22 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2204 80 = true := Eq.refl true
theorem clean01_pe_chk_26 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2545 78 = true := Eq.refl true
theorem clean01_pe_chk_30 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2892 90 = true := Eq.refl true
theorem clean01_pe_chk_34 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 3289 107 = true := Eq.refl true
theorem clean01_pe_chk_38 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 3909 109 = true := Eq.refl true
theorem clean01_pe_chk_42 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 4295 106 = true := Eq.refl true
theorem clean01_pe_chk_46 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 4678 93 = true := Eq.refl true
theorem clean01_pe_chk_50 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 5180 101 = true := Eq.refl true
theorem clean01_pe_chk_54 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 5616 111 = true := Eq.refl true
theorem clean01_pe_chk_58 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 6014 86 = true := Eq.refl true
theorem clean01_pe_chk_62 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 6413 191 = true := Eq.refl true
theorem clean01_pe_chk_66 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 6954 97 = true := Eq.refl true
theorem clean01_pe_chk_70 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 7327 93 = true := Eq.refl true
theorem clean01_pe_chk_74 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 7815 163 = true := Eq.refl true
theorem clean01_pe_chk_78 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8258 93 = true := Eq.refl true
theorem clean01_pe_chk_82 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8603 58 = true := Eq.refl true
theorem clean01_pe_chk_86 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8910 129 = true := Eq.refl true
theorem clean01_pe_chk_90 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9343 79 = true := Eq.refl true
theorem clean01_pe_chk_94 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9616 64 = true := Eq.refl true
theorem clean01_pe_chk_98 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9862 71 = true := Eq.refl true
theorem clean01_pe_chk_102 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 10218 168 = true := Eq.refl true
theorem clean01_pe_chk_106 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 10752 107 = true := Eq.refl true
theorem clean01_pe_chk_110 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 11194 140 = true := Eq.refl true
theorem clean01_pe_chk_114 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 11596 92 = true := Eq.refl true
theorem clean01_pe_chk_118 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 12140 93 = true := Eq.refl true
theorem clean01_pe_chk_122 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 12546 130 = true := Eq.refl true
theorem clean01_pe_chk_126 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 13005 102 = true := Eq.refl true
theorem clean01_pe_chk_130 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 13459 242 = true := Eq.refl true
theorem clean01_pe_chk_134 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 14119 161 = true := Eq.refl true
theorem clean01_pe_chk_138 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 14685 89 = true := Eq.refl true
theorem clean01_pe_chk_142 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 14998 76 = true := Eq.refl true
theorem clean01_pe_chk_146 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 15321 164 = true := Eq.refl true
theorem clean01_pe_chk_150 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 15858 96 = true := Eq.refl true
theorem clean01_pe_chk_154 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16201 80 = true := Eq.refl true
theorem clean01_pe_chk_158 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16616 106 = true := Eq.refl true
theorem clean01_pe_chk_162 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16948 63 = true := Eq.refl true
theorem clean01_pe_chk_166 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17278 96 = true := Eq.refl true
theorem clean01_pe_chk_170 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17580 62 = true := Eq.refl true
theorem clean01_pe_chk_174 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17815 55 = true := Eq.refl true
theorem clean01_pe_chk_178 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18051 68 = true := Eq.refl true
theorem clean01_pe_chk_182 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18411 76 = true := Eq.refl true
theorem clean01_pe_chk_186 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18699 55 = true := Eq.refl true
theorem clean01_pe_chk_190 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18913 55 = true := Eq.refl true
theorem clean01_pe_chk_194 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19140 67 = true := Eq.refl true
theorem clean01_pe_chk_198 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19506 88 = true := Eq.refl true
theorem clean01_pe_chk_202 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19835 61 = true := Eq.refl true
theorem clean01_pe_chk_206 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 20077 73 = true := Eq.refl true
theorem clean01_pe_chk_210 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 20359 110 = true := Eq.refl true
theorem clean01_pe_chk_214 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 20912 113 = true := Eq.refl true
theorem clean01_pe_chk_218 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21331 121 = true := Eq.refl true
theorem clean01_pe_chk_222 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21687 63 = true := Eq.refl true
theorem clean01_pe_chk_226 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21924 58 = true := Eq.refl true
theorem clean01_pe_chk_230 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22136 60 = true := Eq.refl true
theorem clean01_pe_chk_234 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22343 93 = true := Eq.refl true
theorem clean01_pe_chk_238 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22885 100 = true := Eq.refl true
theorem clean01_pe_chk_242 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 23385 88 = true := Eq.refl true
theorem clean01_pe_chk_246 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 23672 116 = true := Eq.refl true
theorem clean01_pe_chk_250 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 24168 88 = true := Eq.refl true
theorem clean01_pe_chk_254 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 24657 115 = true := Eq.refl true
theorem clean01_pe_chk_258 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25097 110 = true := Eq.refl true
theorem clean01_pe_chk_262 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25456 79 = true := Eq.refl true
theorem clean01_pe_chk_266 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25818 96 = true := Eq.refl true
theorem clean01_pe_chk_270 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26131 49 = true := Eq.refl true
theorem clean01_pe_chk_274 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26339 59 = true := Eq.refl true
theorem clean01_pe_chk_278 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26792 97 = true := Eq.refl true
theorem clean01_pe_chk_282 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27151 78 = true := Eq.refl true
theorem clean01_pe_chk_286 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27512 77 = true := Eq.refl true
theorem clean01_pe_chk_290 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27784 79 = true := Eq.refl true
theorem clean01_pe_chk_294 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 28177 116 = true := Eq.refl true
theorem clean01_pe_chk_298 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 28653 94 = true := Eq.refl true
theorem clean01_pe_chk_302 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29077 74 = true := Eq.refl true
theorem clean01_pe_chk_306 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29348 72 = true := Eq.refl true
theorem clean01_pe_chk_310 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29740 85 = true := Eq.refl true
theorem clean01_pe_chk_314 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30008 93 = true := Eq.refl true
theorem clean01_pe_chk_318 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30319 54 = true := Eq.refl true
theorem clean01_pe_chk_322 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30585 48 = true := Eq.refl true
theorem clean01_pe_chk_326 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30877 66 = true := Eq.refl true
theorem clean01_pe_chk_330 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31129 124 = true := Eq.refl true
theorem clean01_pe_chk_334 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31469 78 = true := Eq.refl true
theorem clean01_pe_chk_338 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31852 72 = true := Eq.refl true
theorem clean01_pe_chk_342 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 32230 101 = true := Eq.refl true
theorem clean01_pe_chk_346 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 32574 130 = true := Eq.refl true
theorem clean01_pe_chk_350 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 32961 100 = true := Eq.refl true
theorem clean01_pe_chk_354 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33324 73 = true := Eq.refl true
theorem clean01_pe_chk_358 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33689 112 = true := Eq.refl true
theorem clean01_pe_chk_362 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34047 97 = true := Eq.refl true
theorem clean01_pe_chk_366 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34409 89 = true := Eq.refl true
theorem clean01_pe_chk_370 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34813 87 = true := Eq.refl true
theorem clean01_pe_chk_374 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35204 93 = true := Eq.refl true
theorem clean01_pe_chk_378 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35527 108 = true := Eq.refl true
theorem clean01_pe_chk_382 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35869 65 = true := Eq.refl true
theorem clean01_pe_chk_386 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36246 102 = true := Eq.refl true
theorem clean01_pe_chk_390 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36555 91 = true := Eq.refl true
theorem clean01_pe_chk_394 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36854 50 = true := Eq.refl true
theorem clean01_pe_chk_398 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 37089 157 = true := Eq.refl true
theorem clean01_pe_chk_402 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 37705 207 = true := Eq.refl true
theorem clean01_pe_chk_406 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 38165 71 = true := Eq.refl true
theorem clean01_pe_chk_410 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 38511 119 = true := Eq.refl true
theorem clean01_pe_chk_414 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 38920 105 = true := Eq.refl true
theorem clean01_pe_chk_418 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 39349 88 = true := Eq.refl true
theorem clean01_pe_chk_422 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 39769 83 = true := Eq.refl true
theorem clean01_pe_chk_426 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 40076 74 = true := Eq.refl true
theorem clean01_pe_chk_430 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 40471 92 = true := Eq.refl true
theorem clean01_pe_chk_434 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 40945 96 = true := Eq.refl true
theorem clean01_pe_chk_438 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 41420 103 = true := Eq.refl true
theorem clean01_pe_chk_442 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 41807 100 = true := Eq.refl true
theorem clean01_pe_chk_446 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42221 68 = true := Eq.refl true
theorem clean01_pe_chk_450 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42505 112 = true := Eq.refl true
theorem clean01_pe_chk_454 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42927 80 = true := Eq.refl true
theorem clean01_pe_chk_458 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43308 96 = true := Eq.refl true
theorem clean01_pe_chk_462 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43624 75 = true := Eq.refl true
theorem clean01_pe_chk_466 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44014 119 = true := Eq.refl true
theorem clean01_pe_chk_470 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44380 66 = true := Eq.refl true
theorem clean01_pe_chk_474 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44764 64 = true := Eq.refl true
theorem clean01_pe_chk_478 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 45068 89 = true := Eq.refl true
theorem clean01_pe_chk_482 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 45395 111 = true := Eq.refl true
theorem clean01_pe_chk_486 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 45853 167 = true := Eq.refl true
theorem clean01_pe_chk_490 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 46363 83 = true := Eq.refl true
theorem clean01_pe_chk_494 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 46724 155 = true := Eq.refl true
theorem clean01_pe_chk_498 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 47261 84 = true := Eq.refl true
theorem clean01_pe_chk_502 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 47677 87 = true := Eq.refl true
theorem clean01_pe_chk_506 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 48189 219 = true := Eq.refl true
theorem clean01_pe_chk_510 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 48932 223 = true := Eq.refl true
theorem clean01_node_chk_2 : checkRangeFast (clean01_checkNodeAll) 866 438 = true := Eq.refl true
theorem clean01_node_chk_6 : checkRangeFast (clean01_checkNodeAll) 2610 437 = true := Eq.refl true
theorem clean01_node_chk_10 : checkRangeFast (clean01_checkNodeAll) 4460 443 = true := Eq.refl true
theorem clean01_node_chk_14 : checkRangeFast (clean01_checkNodeAll) 6212 493 = true := Eq.refl true
theorem clean01_node_chk_18 : checkRangeFast (clean01_checkNodeAll) 9154 475 = true := Eq.refl true
theorem clean01_node_chk_22 : checkRangeFast (clean01_checkNodeAll) 11228 1813 = true := Eq.refl true
theorem clean01_node_chk_26 : checkRangeFast (clean01_checkNodeAll) 14352 437 = true := Eq.refl true
theorem clean01_node_chk_30 : checkRangeFast (clean01_checkNodeAll) 17662 433 = true := Eq.refl true
theorem clean01_node_chk_34 : checkRangeFast (clean01_checkNodeAll) 19477 2145 = true := Eq.refl true
theorem clean01_node_chk_38 : checkRangeFast (clean01_checkNodeAll) 24124 870 = true := Eq.refl true
theorem clean01_node_chk_42 : checkRangeFast (clean01_checkNodeAll) 27155 638 = true := Eq.refl true
theorem clean01_node_chk_46 : checkRangeFast (clean01_checkNodeAll) 31225 699 = true := Eq.refl true
theorem clean01_node_chk_50 : checkRangeFast (clean01_checkNodeAll) 35352 697 = true := Eq.refl true
theorem clean01_node_chk_54 : checkRangeFast (clean01_checkNodeAll) 39480 699 = true := Eq.refl true
theorem clean01_node_chk_58 : checkRangeFast (clean01_checkNodeAll) 43946 708 = true := Eq.refl true
theorem clean01_node_chk_62 : checkRangeFast (clean01_checkNodeAll) 48207 716 = true := Eq.refl true
theorem clean01_node_chk_66 : checkRangeFast (clean01_checkNodeAll) 52474 713 = true := Eq.refl true
theorem clean01_node_chk_70 : checkRangeFast (clean01_checkNodeAll) 56740 713 = true := Eq.refl true
theorem clean01_node_chk_74 : checkRangeFast (clean01_checkNodeAll) 61010 708 = true := Eq.refl true
theorem clean01_node_chk_78 : checkRangeFast (clean01_checkNodeAll) 65275 709 = true := Eq.refl true
theorem clean01_node_chk_82 : checkRangeFast (clean01_checkNodeAll) 69538 712 = true := Eq.refl true
theorem clean01_node_chk_86 : checkRangeFast (clean01_checkNodeAll) 73806 714 = true := Eq.refl true
theorem clean01_node_chk_90 : checkRangeFast (clean01_checkNodeAll) 78072 713 = true := Eq.refl true
theorem clean01_node_chk_94 : checkRangeFast (clean01_checkNodeAll) 82329 720 = true := Eq.refl true
theorem clean01_node_chk_98 : checkRangeFast (clean01_checkNodeAll) 86589 727 = true := Eq.refl true
theorem clean01_node_chk_102 : checkRangeFast (clean01_checkNodeAll) 90863 717 = true := Eq.refl true
theorem clean01_node_chk_106 : checkRangeFast (clean01_checkNodeAll) 94806 692 = true := Eq.refl true
theorem clean01_node_chk_110 : checkRangeFast (clean01_checkNodeAll) 99259 713 = true := Eq.refl true
theorem clean01_node_chk_114 : checkRangeFast (clean01_checkNodeAll) 103163 473 = true := Eq.refl true
theorem clean01_node_chk_118 : checkRangeFast (clean01_checkNodeAll) 105961 1388 = true := Eq.refl true
theorem clean01_node_chk_122 : checkRangeFast (clean01_checkNodeAll) 109699 1837 = true := Eq.refl true
theorem clean01_node_chk_126 : checkRangeFast (clean01_checkNodeAll) 113553 2308 = true := Eq.refl true
theorem clean01_node_chk_130 : checkRangeFast (clean01_checkNodeAll) 118070 2062 = true := Eq.refl true
theorem clean01_node_chk_134 : checkRangeFast (clean01_checkNodeAll) 122966 1467 = true := Eq.refl true
theorem clean01_node_chk_138 : checkRangeFast (clean01_checkNodeAll) 126467 2007 = true := Eq.refl true
theorem clean01_node_chk_142 : checkRangeFast (clean01_checkNodeAll) 130562 1577 = true := Eq.refl true
theorem clean01_node_chk_146 : checkRangeFast (clean01_checkNodeAll) 134507 1319 = true := Eq.refl true
theorem clean01_node_chk_150 : checkRangeFast (clean01_checkNodeAll) 138664 914 = true := Eq.refl true
theorem clean01_node_chk_154 : checkRangeFast (clean01_checkNodeAll) 143402 1565 = true := Eq.refl true
theorem clean01_node_chk_158 : checkRangeFast (clean01_checkNodeAll) 147989 2041 = true := Eq.refl true
theorem clean01_node_chk_162 : checkRangeFast (clean01_checkNodeAll) 152539 2085 = true := Eq.refl true
theorem clean01_node_chk_166 : checkRangeFast (clean01_checkNodeAll) 157921 1303 = true := Eq.refl true
theorem clean01_node_chk_170 : checkRangeFast (clean01_checkNodeAll) 162795 570 = true := Eq.refl true
theorem clean01_node_chk_174 : checkRangeFast (clean01_checkNodeAll) 167566 1030 = true := Eq.refl true
theorem clean01_node_chk_178 : checkRangeFast (clean01_checkNodeAll) 172668 951 = true := Eq.refl true
theorem clean01_node_chk_182 : checkRangeFast (clean01_checkNodeAll) 176915 698 = true := Eq.refl true
theorem clean01_node_chk_186 : checkRangeFast (clean01_checkNodeAll) 181628 1454 = true := Eq.refl true
theorem clean01_node_chk_190 : checkRangeFast (clean01_checkNodeAll) 187329 1790 = true := Eq.refl true
theorem clean01_node_chk_194 : checkRangeFast (clean01_checkNodeAll) 193391 1027 = true := Eq.refl true
theorem clean01_node_chk_198 : checkRangeFast (clean01_checkNodeAll) 198704 1428 = true := Eq.refl true
theorem clean01_node_chk_202 : checkRangeFast (clean01_checkNodeAll) 204433 1732 = true := Eq.refl true
theorem clean01_node_chk_206 : checkRangeFast (clean01_checkNodeAll) 210094 2054 = true := Eq.refl true
theorem clean01_node_chk_210 : checkRangeFast (clean01_checkNodeAll) 218450 1260 = true := Eq.refl true
theorem clean01_node_chk_214 : checkRangeFast (clean01_checkNodeAll) 224510 2094 = true := Eq.refl true
theorem clean01_node_chk_218 : checkRangeFast (clean01_checkNodeAll) 228287 494 = true := Eq.refl true
theorem clean01_node_chk_222 : checkRangeFast (clean01_checkNodeAll) 233188 1862 = true := Eq.refl true
theorem clean01_node_chk_226 : checkRangeFast (clean01_checkNodeAll) 239300 936 = true := Eq.refl true
theorem clean01_node_chk_230 : checkRangeFast (clean01_checkNodeAll) 244242 1488 = true := Eq.refl true
theorem clean01_node_chk_234 : checkRangeFast (clean01_checkNodeAll) 249884 1832 = true := Eq.refl true
theorem clean01_node_chk_238 : checkRangeFast (clean01_checkNodeAll) 254810 2226 = true := Eq.refl true
theorem clean01_node_chk_242 : checkRangeFast (clean01_checkNodeAll) 261346 653 = true := Eq.refl true
theorem clean01_node_chk_246 : checkRangeFast (clean01_checkNodeAll) 265357 687 = true := Eq.refl true
theorem clean01_node_chk_250 : checkRangeFast (clean01_checkNodeAll) 270357 1273 = true := Eq.refl true
theorem clean01_node_chk_254 : checkRangeFast (clean01_checkNodeAll) 277269 1894 = true := Eq.refl true
theorem clean01_node_chk_258 : checkRangeFast (clean01_checkNodeAll) 284543 2191 = true := Eq.refl true
theorem clean01_node_chk_262 : checkRangeFast (clean01_checkNodeAll) 292083 2148 = true := Eq.refl true
theorem clean01_node_chk_266 : checkRangeFast (clean01_checkNodeAll) 300474 2050 = true := Eq.refl true
theorem clean01_node_chk_270 : checkRangeFast (clean01_checkNodeAll) 308872 1932 = true := Eq.refl true
theorem clean01_node_chk_274 : checkRangeFast (clean01_checkNodeAll) 317481 1957 = true := Eq.refl true
theorem clean01_node_chk_278 : checkRangeFast (clean01_checkNodeAll) 325626 777 = true := Eq.refl true
theorem clean01_node_chk_282 : checkRangeFast (clean01_checkNodeAll) 330464 1063 = true := Eq.refl true
theorem clean01_node_chk_286 : checkRangeFast (clean01_checkNodeAll) 335578 2384 = true := Eq.refl true
theorem clean01_node_chk_290 : checkRangeFast (clean01_checkNodeAll) 344040 2827 = true := Eq.refl true
theorem clean01_node_chk_294 : checkRangeFast (clean01_checkNodeAll) 352623 2824 = true := Eq.refl true
theorem clean01_node_chk_298 : checkRangeFast (clean01_checkNodeAll) 359712 2367 = true := Eq.refl true
theorem clean01_node_chk_302 : checkRangeFast (clean01_checkNodeAll) 369684 2895 = true := Eq.refl true
theorem clean01_node_chk_306 : checkRangeFast (clean01_checkNodeAll) 380288 2367 = true := Eq.refl true
theorem clean01_node_chk_310 : checkRangeFast (clean01_checkNodeAll) 390325 2993 = true := Eq.refl true
theorem clean01_node_chk_314 : checkRangeFast (clean01_checkNodeAll) 401045 2412 = true := Eq.refl true
theorem clean01_node_chk_318 : checkRangeFast (clean01_checkNodeAll) 411341 2775 = true := Eq.refl true
theorem clean01_node_chk_322 : checkRangeFast (clean01_checkNodeAll) 421843 2473 = true := Eq.refl true
theorem clean01_node_chk_326 : checkRangeFast (clean01_checkNodeAll) 432509 2426 = true := Eq.refl true
theorem clean01_node_chk_330 : checkRangeFast (clean01_checkNodeAll) 442662 2783 = true := Eq.refl true
theorem clean01_node_chk_334 : checkRangeFast (clean01_checkNodeAll) 453472 2411 = true := Eq.refl true
theorem clean01_node_chk_338 : checkRangeFast (clean01_checkNodeAll) 463698 2992 = true := Eq.refl true
theorem clean01_node_chk_342 : checkRangeFast (clean01_checkNodeAll) 474189 2406 = true := Eq.refl true
theorem clean01_node_chk_346 : checkRangeFast (clean01_checkNodeAll) 484867 2992 = true := Eq.refl true
theorem clean01_node_chk_350 : checkRangeFast (clean01_checkNodeAll) 495870 2674 = true := Eq.refl true
theorem clean01_node_chk_354 : checkRangeFast (clean01_checkNodeAll) 506814 2823 = true := Eq.refl true
theorem clean01_node_chk_358 : checkRangeFast (clean01_checkNodeAll) 517878 2674 = true := Eq.refl true
theorem clean01_node_chk_362 : checkRangeFast (clean01_checkNodeAll) 528831 2674 = true := Eq.refl true
theorem clean01_node_chk_366 : checkRangeFast (clean01_checkNodeAll) 539845 2992 = true := Eq.refl true
theorem clean01_node_chk_370 : checkRangeFast (clean01_checkNodeAll) 551178 2604 = true := Eq.refl true
theorem clean01_node_chk_374 : checkRangeFast (clean01_checkNodeAll) 562500 2908 = true := Eq.refl true
theorem clean01_node_chk_378 : checkRangeFast (clean01_checkNodeAll) 574107 2968 = true := Eq.refl true
theorem clean01_node_chk_382 : checkRangeFast (clean01_checkNodeAll) 585841 2862 = true := Eq.refl true
theorem clean01_node_chk_386 : checkRangeFast (clean01_checkNodeAll) 597468 2912 = true := Eq.refl true
theorem clean01_node_chk_390 : checkRangeFast (clean01_checkNodeAll) 609084 2991 = true := Eq.refl true
theorem clean01_vext_chk_2 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 130 39 = true := Eq.refl true
theorem clean01_vext_chk_6 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 316 97 = true := Eq.refl true
theorem clean01_vext_chk_10 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 759 164 = true := Eq.refl true
theorem clean01_vext_chk_14 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 1380 102 = true := Eq.refl true
theorem clean01_vext_chk_18 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 1912 159 = true := Eq.refl true
theorem clean01_vext_chk_22 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 2320 74 = true := Eq.refl true
theorem clean01_vext_chk_26 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 2654 140 = true := Eq.refl true
theorem clean01_vext_chk_30 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 3313 88 = true := Eq.refl true
theorem clean01_vext_chk_34 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 3700 89 = true := Eq.refl true
theorem clean01_vext_chk_38 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 4054 168 = true := Eq.refl true
theorem clean01_vext_chk_42 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 5010 242 = true := Eq.refl true
theorem clean01_vext_chk_46 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 5849 198 = true := Eq.refl true
theorem clean01_vext_chk_50 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 6689 205 = true := Eq.refl true
theorem clean01_vext_chk_54 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 7559 207 = true := Eq.refl true
theorem clean01_vext_chk_58 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 8421 204 = true := Eq.refl true
theorem clean01_vext_chk_62 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 9251 204 = true := Eq.refl true
theorem clean01_vext_chk_66 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 10053 166 = true := Eq.refl true
theorem clean01_vext_chk_70 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 10970 229 = true := Eq.refl true
theorem clean01_vext_chk_74 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 11755 349 = true := Eq.refl true
theorem clean01_vext_chk_78 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 13637 58 = true := Eq.refl true
theorem clean01_vext_chk_82 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 13927 121 = true := Eq.refl true
theorem clean01_vext_chk_86 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 14589 159 = true := Eq.refl true
theorem clean01_vext_chk_90 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 15340 121 = true := Eq.refl true
theorem clean01_vext_chk_94 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 15950 156 = true := Eq.refl true
theorem clean01_vext_chk_98 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 16457 109 = true := Eq.refl true
theorem clean01_vext_chk_102 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 17158 179 = true := Eq.refl true
theorem clean01_vext_chk_106 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 18004 151 = true := Eq.refl true
theorem clean01_vext_chk_110 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 18750 176 = true := Eq.refl true
theorem clean01_vext_chk_114 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 19404 160 = true := Eq.refl true
theorem clean01_vext_chk_118 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 20092 289 = true := Eq.refl true
theorem clean01_vext_chk_122 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 21100 163 = true := Eq.refl true
theorem clean01_vext_chk_126 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 21818 240 = true := Eq.refl true
theorem clean01_vext_chk_130 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 22620 161 = true := Eq.refl true
theorem clean01_vext_chk_134 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 23328 195 = true := Eq.refl true
theorem clean01_vext_chk_138 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 24103 204 = true := Eq.refl true
theorem clean01_vext_chk_142 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 25564 490 = true := Eq.refl true
theorem clean01_vext_chk_146 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 26507 169 = true := Eq.refl true
theorem clean01_vext_chk_150 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 27391 153 = true := Eq.refl true
theorem clean01_vext_chk_154 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 28167 141 = true := Eq.refl true
theorem clean01_vext_chk_158 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 28821 206 = true := Eq.refl true
theorem clean01_vext_chk_162 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 29855 173 = true := Eq.refl true
theorem clean01_vext_chk_166 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 30571 290 = true := Eq.refl true
theorem clean01_vext_chk_170 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 31521 224 = true := Eq.refl true
theorem clean01_vext_chk_174 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 32505 218 = true := Eq.refl true
theorem clean01_vext_chk_178 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 33199 156 = true := Eq.refl true
theorem clean01_vext_chk_182 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 34084 198 = true := Eq.refl true
theorem clean01_vext_chk_186 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 34932 250 = true := Eq.refl true
theorem clean01_vext_chk_190 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 36136 379 = true := Eq.refl true
theorem clean01_vext_chk_194 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 37278 228 = true := Eq.refl true
theorem clean01_vext_chk_198 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 38071 135 = true := Eq.refl true
theorem clean01_vext_chk_202 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 38823 266 = true := Eq.refl true
theorem clean01_vext_chk_206 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 40055 207 = true := Eq.refl true
theorem clean01_vext_chk_210 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 40852 172 = true := Eq.refl true
theorem clean01_vext_chk_214 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 41683 336 = true := Eq.refl true
theorem clean01_vext_chk_218 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 42744 143 = true := Eq.refl true
theorem clean01_vext_chk_222 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 43391 191 = true := Eq.refl true
theorem clean01_vext_chk_226 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 44418 170 = true := Eq.refl true
theorem clean01_vext_chk_230 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 45356 138 = true := Eq.refl true
theorem clean01_vext_chk_234 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 45912 137 = true := Eq.refl true
theorem clean01_vext_chk_238 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 46411 97 = true := Eq.refl true
theorem clean01_vext_chk_242 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 46849 301 = true := Eq.refl true
theorem clean01_vext_chk_246 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 47769 220 = true := Eq.refl true
theorem clean01_vext_chk_250 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 48909 269 = true := Eq.refl true
theorem clean01_vext_chk_254 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 49976 362 = true := Eq.refl true
theorem clean01_vext_chk_258 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 51004 187 = true := Eq.refl true
theorem clean01_vext_chk_262 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 51739 166 = true := Eq.refl true
theorem clean01_vext_chk_266 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 52541 289 = true := Eq.refl true
theorem clean01_vext_chk_270 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 53890 280 = true := Eq.refl true
theorem clean01_vext_chk_274 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 55176 269 = true := Eq.refl true
theorem clean01_vext_chk_278 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 56158 213 = true := Eq.refl true
theorem clean01_vext_chk_282 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 57247 430 = true := Eq.refl true
theorem clean01_vext_chk_286 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 58355 258 = true := Eq.refl true
theorem clean01_vext_chk_290 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 59795 340 = true := Eq.refl true
theorem clean01_vext_chk_294 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 61190 270 = true := Eq.refl true
theorem clean01_vext_chk_298 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 62163 304 = true := Eq.refl true
theorem clean01_vext_chk_302 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 63280 256 = true := Eq.refl true
theorem clean01_vext_chk_306 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 64258 226 = true := Eq.refl true
theorem clean01_vext_chk_310 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 65333 310 = true := Eq.refl true
theorem clean01_vext_chk_314 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 66491 361 = true := Eq.refl true
theorem clean01_vext_chk_318 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 67744 216 = true := Eq.refl true
theorem clean01_vext_chk_322 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 68734 334 = true := Eq.refl true
theorem clean01_vext_chk_326 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 69983 283 = true := Eq.refl true
theorem clean01_vext_chk_330 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 70956 176 = true := Eq.refl true
theorem clean01_vext_chk_334 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 72424 216 = true := Eq.refl true
theorem clean01_vext_chk_338 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 73742 371 = true := Eq.refl true
theorem clean01_vext_chk_342 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 75143 376 = true := Eq.refl true
theorem clean01_vext_chk_346 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 76661 285 = true := Eq.refl true
theorem clean01_vext_chk_350 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 78162 462 = true := Eq.refl true
theorem clean01_vext_chk_354 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 80050 356 = true := Eq.refl true
theorem clean01_vext_chk_358 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 81847 400 = true := Eq.refl true
theorem clean01_vext_chk_362 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 83172 485 = true := Eq.refl true
theorem clean01_vext_chk_366 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 85097 602 = true := Eq.refl true
theorem clean01_vext_chk_370 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 86993 418 = true := Eq.refl true
theorem clean01_vext_chk_374 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 88769 381 = true := Eq.refl true
theorem clean01_vext_chk_378 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 90704 429 = true := Eq.refl true
theorem clean01_vext_chk_382 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 92344 306 = true := Eq.refl true
theorem clean01_vext_chk_386 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 93898 478 = true := Eq.refl true
theorem clean01_vext_chk_390 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 95543 318 = true := Eq.refl true
theorem clean01_vext_chk_394 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 97131 772 = true := Eq.refl true
theorem clean01_vext_chk_398 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 99317 660 = true := Eq.refl true
theorem clean01_vext_chk_402 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 101087 453 = true := Eq.refl true
theorem clean01_vext_chk_406 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 102708 390 = true := Eq.refl true
theorem clean01_vext_chk_410 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 104276 435 = true := Eq.refl true
theorem clean01_vext_chk_414 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 106239 681 = true := Eq.refl true
theorem clean01_vext_chk_418 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 108611 340 = true := Eq.refl true
theorem clean01_vext_chk_422 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 110731 472 = true := Eq.refl true
theorem clean01_vext_chk_426 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 112057 301 = true := Eq.refl true
theorem clean01_vext_chk_430 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 113092 299 = true := Eq.refl true
theorem clean01_vext_chk_434 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 114287 347 = true := Eq.refl true
theorem clean01_vext_chk_438 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 116759 856 = true := Eq.refl true
theorem clean01_vext_chk_442 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 119730 374 = true := Eq.refl true
theorem clean01_vext_chk_446 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 121361 528 = true := Eq.refl true
theorem clean01_init_chk_2 : checkRangeFast (clean01_checkInitOne) 20 10 = true := Eq.refl true
theorem clean01_init_chk_6 : checkRangeFast (clean01_checkInitOne) 60 10 = true := Eq.refl true
theorem clean01_init_chk_10 : checkRangeFast (clean01_checkInitOne) 100 10 = true := Eq.refl true
theorem clean01_init_chk_14 : checkRangeFast (clean01_checkInitOne) 140 10 = true := Eq.refl true
theorem clean01_init_chk_18 : checkRangeFast (clean01_checkInitOne) 180 10 = true := Eq.refl true
theorem clean01_init_chk_22 : checkRangeFast (clean01_checkInitOne) 220 9 = true := Eq.refl true
theorem clean01_edge_chk_2 : checkRangeFast (clean01_checkEdgeOne) 160 80 = true := Eq.refl true
theorem clean01_edge_chk_6 : checkRangeFast (clean01_checkEdgeOne) 480 80 = true := Eq.refl true
theorem clean01_edge_chk_10 : checkRangeFast (clean01_checkEdgeOne) 800 80 = true := Eq.refl true
theorem clean01_edge_chk_14 : checkRangeFast (clean01_checkEdgeOne) 1120 80 = true := Eq.refl true
theorem clean01_edge_chk_18 : checkRangeFast (clean01_checkEdgeOne) 1440 80 = true := Eq.refl true
theorem clean01_edge_chk_22 : checkRangeFast (clean01_checkEdgeOne) 1760 80 = true := Eq.refl true
private theorem clean01_edge_chk_26_a : checkRangeFast (clean01_checkEdgeOne) 2080 20 = true := Eq.refl true
private theorem clean01_edge_chk_26_b : checkRangeFast (clean01_checkEdgeOne) 2100 20 = true := Eq.refl true
private theorem clean01_edge_chk_26_c : checkRangeFast (clean01_checkEdgeOne) 2120 20 = true := Eq.refl true
private theorem clean01_edge_chk_26_d : checkRangeFast (clean01_checkEdgeOne) 2140 20 = true := Eq.refl true
theorem clean01_edge_chk_26 : checkRangeFast (clean01_checkEdgeOne) 2080 80 = true :=
  checkRangeFast_quad clean01_edge_chk_26_a clean01_edge_chk_26_b clean01_edge_chk_26_c clean01_edge_chk_26_d rfl rfl rfl rfl
theorem clean01_edge_chk_30 : checkRangeFast (clean01_checkEdgeOne) 2400 80 = true := Eq.refl true
theorem clean01_edge_chk_34 : checkRangeFast (clean01_checkEdgeOne) 2717 79 = true := Eq.refl true
theorem clean01_edge_chk_38 : checkRangeFast (clean01_checkEdgeOne) 3033 79 = true := Eq.refl true
private theorem clean01_edge_chk_42_a : checkRangeFast (clean01_checkEdgeOne) 3349 20 = true := Eq.refl true
private theorem clean01_edge_chk_42_b : checkRangeFast (clean01_checkEdgeOne) 3369 20 = true := Eq.refl true
private theorem clean01_edge_chk_42_c : checkRangeFast (clean01_checkEdgeOne) 3389 20 = true := Eq.refl true
private theorem clean01_edge_chk_42_d : checkRangeFast (clean01_checkEdgeOne) 3409 19 = true := Eq.refl true
theorem clean01_edge_chk_42 : checkRangeFast (clean01_checkEdgeOne) 3349 79 = true :=
  checkRangeFast_quad clean01_edge_chk_42_a clean01_edge_chk_42_b clean01_edge_chk_42_c clean01_edge_chk_42_d rfl rfl rfl rfl
theorem clean01_edge_chk_46 : checkRangeFast (clean01_checkEdgeOne) 3665 79 = true := Eq.refl true
theorem clean01_edge_chk_50 : checkRangeFast (clean01_checkEdgeOne) 3981 79 = true := Eq.refl true
theorem clean01_edge_chk_54 : checkRangeFast (clean01_checkEdgeOne) 4297 79 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleClean01
