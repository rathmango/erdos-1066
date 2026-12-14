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

theorem clean01_outPool_chk_3 : checkRangeFast (clean01_checkOutPoolOne) 696 232 = true := Eq.refl true
theorem clean01_outPool_chk_7 : checkRangeFast (clean01_checkOutPoolOne) 1624 232 = true := Eq.refl true
theorem clean01_exttbl_chk_3 : checkRangeFast (clean01_checkExtTblRow) 48 16 = true := Eq.refl true
theorem clean01_gMeta_chk_3 : checkRangeFast (clean01_checkGMetaOne) 1607 535 = true := Eq.refl true
theorem clean01_gMeta_chk_7 : checkRangeFast (clean01_checkGMetaOne) 3747 535 = true := Eq.refl true
theorem clean01_gTrans_chk_3 : checkRangeFast (clean01_checkGTransOne) 1170 389 = true := Eq.refl true
theorem clean01_gTrans_chk_7 : checkRangeFast (clean01_checkGTransOne) 2726 389 = true := Eq.refl true
theorem clean01_tgt_chk_3 : checkRangeFast (clean01_checkTgtOne) 1607 535 = true := Eq.refl true
private theorem clean01_tgt_chk_7_a : checkRangeFast (clean01_checkTgtOne) 3747 134 = true := Eq.refl true
private theorem clean01_tgt_chk_7_b : checkRangeFast (clean01_checkTgtOne) 3881 134 = true := Eq.refl true
private theorem clean01_tgt_chk_7_c : checkRangeFast (clean01_checkTgtOne) 4015 134 = true := Eq.refl true
private theorem clean01_tgt_chk_7_d : checkRangeFast (clean01_checkTgtOne) 4149 133 = true := Eq.refl true
theorem clean01_tgt_chk_7 : checkRangeFast (clean01_checkTgtOne) 3747 535 = true :=
  checkRangeFast_quad clean01_tgt_chk_7_a clean01_tgt_chk_7_b clean01_tgt_chk_7_c clean01_tgt_chk_7_d rfl rfl rfl rfl
theorem clean01_stbl_chk_3 : checkRangeFast (checkStepTblRow clean01_stMap clean01_rcps clean01_stepTbl clean01_Ns) 22 7 = true := Eq.refl true
theorem clean01_vst_chk_3 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 177 76 = true := Eq.refl true
theorem clean01_vst_chk_7 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 445 54 = true := Eq.refl true
theorem clean01_vst_chk_11 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 657 58 = true := Eq.refl true
theorem clean01_vst_chk_15 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 878 77 = true := Eq.refl true
theorem clean01_vst_chk_19 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1134 35 = true := Eq.refl true
theorem clean01_vst_chk_23 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1374 63 = true := Eq.refl true
theorem clean01_vst_chk_27 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1624 49 = true := Eq.refl true
theorem clean01_vst_chk_31 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1883 49 = true := Eq.refl true
theorem clean01_vst_chk_35 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2087 45 = true := Eq.refl true
theorem clean01_vst_chk_39 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2354 68 = true := Eq.refl true
theorem clean01_vst_chk_43 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2616 55 = true := Eq.refl true
theorem clean01_vst_chk_47 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2936 82 = true := Eq.refl true
theorem clean01_vst_chk_51 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3250 84 = true := Eq.refl true
theorem clean01_vst_chk_55 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3564 126 = true := Eq.refl true
theorem clean01_vst_chk_59 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3951 115 = true := Eq.refl true
theorem clean01_vst_chk_63 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4300 123 = true := Eq.refl true
theorem clean01_vst_chk_67 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4704 105 = true := Eq.refl true
theorem clean01_vst_chk_71 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4995 154 = true := Eq.refl true
theorem clean01_vst_chk_75 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 5500 114 = true := Eq.refl true
theorem clean01_vst_chk_79 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 5980 127 = true := Eq.refl true
theorem clean01_vst_chk_83 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 6482 79 = true := Eq.refl true
theorem clean01_vst_chk_87 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 6988 149 = true := Eq.refl true
theorem clean01_vst_chk_91 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 7460 188 = true := Eq.refl true
theorem clean01_vst_chk_95 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 8035 118 = true := Eq.refl true
theorem clean01_vst_chk_99 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 8555 138 = true := Eq.refl true
theorem clean01_vst_chk_103 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 9073 127 = true := Eq.refl true
theorem clean01_vst_chk_107 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 9581 129 = true := Eq.refl true
theorem clean01_vst_chk_111 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 10108 115 = true := Eq.refl true
theorem clean01_vst_chk_115 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 10476 116 = true := Eq.refl true
theorem clean01_vst_chk_119 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 10920 92 = true := Eq.refl true
theorem clean01_vst_chk_123 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 11405 162 = true := Eq.refl true
theorem clean01_vst_chk_127 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 11969 105 = true := Eq.refl true
theorem clean01_vst_chk_131 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 12508 133 = true := Eq.refl true
theorem clean01_vst_chk_135 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13019 166 = true := Eq.refl true
theorem clean01_vst_chk_139 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13646 44 = true := Eq.refl true
theorem clean01_vst_chk_143 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13831 27 = true := Eq.refl true
theorem clean01_vst_chk_147 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14023 79 = true := Eq.refl true
theorem clean01_vst_chk_151 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14287 61 = true := Eq.refl true
theorem clean01_vst_chk_155 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14582 66 = true := Eq.refl true
theorem clean01_vst_chk_159 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14853 106 = true := Eq.refl true
theorem clean01_vst_chk_163 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15171 76 = true := Eq.refl true
theorem clean01_vst_chk_167 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15547 63 = true := Eq.refl true
theorem clean01_vst_chk_171 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15917 95 = true := Eq.refl true
theorem clean01_vst_chk_175 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16391 52 = true := Eq.refl true
theorem clean01_vst_chk_179 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16627 66 = true := Eq.refl true
theorem clean01_vst_chk_183 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16926 72 = true := Eq.refl true
theorem clean01_vst_chk_187 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17247 96 = true := Eq.refl true
theorem clean01_vst_chk_191 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17612 80 = true := Eq.refl true
theorem clean01_vst_chk_195 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17957 123 = true := Eq.refl true
theorem clean01_vst_chk_199 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 18376 135 = true := Eq.refl true
theorem clean01_vst_chk_203 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 18827 99 = true := Eq.refl true
theorem clean01_vst_chk_207 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19237 92 = true := Eq.refl true
theorem clean01_vst_chk_211 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19602 71 = true := Eq.refl true
theorem clean01_vst_chk_215 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19913 83 = true := Eq.refl true
theorem clean01_vst_chk_219 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 20265 75 = true := Eq.refl true
theorem clean01_vst_chk_223 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 20664 104 = true := Eq.refl true
theorem clean01_vst_chk_227 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 21033 108 = true := Eq.refl true
theorem clean01_vst_chk_231 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 21454 98 = true := Eq.refl true
theorem clean01_vst_chk_235 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 21857 92 = true := Eq.refl true
theorem clean01_vst_chk_239 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 22318 126 = true := Eq.refl true
theorem clean01_vst_chk_243 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 22823 94 = true := Eq.refl true
theorem clean01_vst_chk_247 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 23322 120 = true := Eq.refl true
theorem clean01_vst_chk_251 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 23822 115 = true := Eq.refl true
theorem clean01_vst_chk_255 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 24325 126 = true := Eq.refl true
theorem clean01_vst_chk_259 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 24826 132 = true := Eq.refl true
theorem clean01_vst_chk_263 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 25302 93 = true := Eq.refl true
theorem clean01_vst_chk_267 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 25799 157 = true := Eq.refl true
theorem clean01_vst_chk_271 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 26272 82 = true := Eq.refl true
theorem clean01_vst_chk_275 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 26656 81 = true := Eq.refl true
theorem clean01_vst_chk_279 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 27043 82 = true := Eq.refl true
theorem clean01_vst_chk_283 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 27418 106 = true := Eq.refl true
theorem clean01_vst_chk_287 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 27813 115 = true := Eq.refl true
theorem clean01_vst_chk_291 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 28262 146 = true := Eq.refl true
theorem clean01_vst_chk_295 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 28750 153 = true := Eq.refl true
theorem clean01_vst_chk_299 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 29270 132 = true := Eq.refl true
theorem clean01_vst_chk_303 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 29734 120 = true := Eq.refl true
theorem clean01_vst_chk_307 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 30237 140 = true := Eq.refl true
theorem clean01_vst_chk_311 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 30731 117 = true := Eq.refl true
theorem clean01_vst_chk_315 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31104 56 = true := Eq.refl true
theorem clean01_vst_chk_319 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31410 95 = true := Eq.refl true
theorem clean01_vst_chk_323 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31816 116 = true := Eq.refl true
theorem clean01_vst_chk_327 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 32264 117 = true := Eq.refl true
theorem clean01_vst_chk_331 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 32712 92 = true := Eq.refl true
theorem clean01_vst_chk_335 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 33149 124 = true := Eq.refl true
theorem clean01_vst_chk_339 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 33556 95 = true := Eq.refl true
theorem clean01_vst_chk_343 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 33945 85 = true := Eq.refl true
theorem clean01_vst_chk_347 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 34386 104 = true := Eq.refl true
theorem clean01_vst_chk_351 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 34929 109 = true := Eq.refl true
theorem clean01_vst_chk_355 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 35386 99 = true := Eq.refl true
theorem clean01_vst_chk_359 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 35818 173 = true := Eq.refl true
theorem clean01_vst_chk_363 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 36368 118 = true := Eq.refl true
theorem clean01_vst_chk_367 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 36836 160 = true := Eq.refl true
theorem clean01_vst_chk_371 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 37308 161 = true := Eq.refl true
theorem clean01_vst_chk_375 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 37819 101 = true := Eq.refl true
theorem clean01_vst_chk_379 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 38340 99 = true := Eq.refl true
theorem clean01_vst_chk_383 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 38724 89 = true := Eq.refl true
theorem clean01_vst_chk_387 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 39173 111 = true := Eq.refl true
theorem clean01_vst_chk_391 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 39630 91 = true := Eq.refl true
theorem clean01_vst_chk_395 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 40070 158 = true := Eq.refl true
theorem clean01_vst_chk_399 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 40531 110 = true := Eq.refl true
theorem clean01_vst_chk_403 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 41011 176 = true := Eq.refl true
theorem clean01_vst_chk_407 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 41526 121 = true := Eq.refl true
theorem clean01_vst_chk_411 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 42023 136 = true := Eq.refl true
theorem clean01_vst_chk_415 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 42522 110 = true := Eq.refl true
theorem clean01_vst_chk_419 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 42917 101 = true := Eq.refl true
theorem clean01_vst_chk_423 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 43309 75 = true := Eq.refl true
theorem clean01_vst_chk_427 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 43724 87 = true := Eq.refl true
theorem clean01_vst_chk_431 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 44148 80 = true := Eq.refl true
theorem clean01_vst_chk_435 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 44594 99 = true := Eq.refl true
theorem clean01_vst_chk_439 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 45028 108 = true := Eq.refl true
theorem clean01_vst_chk_443 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 45440 130 = true := Eq.refl true
theorem clean01_vst_chk_447 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 45879 173 = true := Eq.refl true
theorem clean01_vst_chk_451 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 46366 172 = true := Eq.refl true
theorem clean01_vst_chk_455 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 46909 97 = true := Eq.refl true
theorem clean01_vst_chk_459 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 47318 93 = true := Eq.refl true
theorem clean01_vst_chk_463 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 47774 92 = true := Eq.refl true
theorem clean01_vst_chk_467 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 48211 122 = true := Eq.refl true
theorem clean01_vst_chk_471 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 48694 97 = true := Eq.refl true
theorem clean01_vst_chk_475 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 49092 192 = true := Eq.refl true
theorem clean01_vst_chk_479 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 49635 98 = true := Eq.refl true
theorem clean01_vst_chk_483 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 50133 125 = true := Eq.refl true
theorem clean01_vst_chk_487 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 50653 127 = true := Eq.refl true
theorem clean01_vst_chk_491 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 51130 134 = true := Eq.refl true
theorem clean01_vst_chk_495 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 51588 166 = true := Eq.refl true
theorem clean01_vst_chk_499 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 52169 106 = true := Eq.refl true
theorem clean01_vst_chk_503 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 52656 176 = true := Eq.refl true
theorem clean01_vst_chk_507 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 53238 117 = true := Eq.refl true
theorem clean01_vst_chk_511 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 53760 115 = true := Eq.refl true
theorem clean01_vst_chk_515 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 54326 108 = true := Eq.refl true
theorem clean01_vst_chk_519 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 54863 120 = true := Eq.refl true
theorem clean01_vst_chk_523 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 55415 112 = true := Eq.refl true
theorem clean01_vst_chk_527 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 55940 150 = true := Eq.refl true
theorem clean01_vst_chk_531 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 56503 116 = true := Eq.refl true
theorem clean01_vst_chk_535 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 56961 105 = true := Eq.refl true
theorem clean01_vst_chk_539 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 57460 114 = true := Eq.refl true
theorem clean01_vst_chk_543 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 57946 140 = true := Eq.refl true
theorem clean01_vst_chk_547 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 58504 130 = true := Eq.refl true
theorem clean01_vst_chk_551 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 59053 122 = true := Eq.refl true
theorem clean01_vst_chk_555 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 59554 167 = true := Eq.refl true
theorem clean01_vst_chk_559 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 60133 142 = true := Eq.refl true
theorem clean01_vst_chk_563 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 60716 133 = true := Eq.refl true
theorem clean01_vst_chk_567 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 61276 115 = true := Eq.refl true
theorem clean01_vst_chk_571 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 61787 145 = true := Eq.refl true
theorem clean01_vst_chk_575 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 62340 130 = true := Eq.refl true
theorem clean01_vst_chk_579 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 62868 120 = true := Eq.refl true
theorem clean01_vst_chk_583 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 63333 159 = true := Eq.refl true
theorem clean01_vst_chk_587 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 63859 165 = true := Eq.refl true
theorem clean01_vst_chk_591 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 64379 127 = true := Eq.refl true
theorem clean01_vst_chk_595 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 64890 100 = true := Eq.refl true
theorem clean01_vst_chk_599 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 65366 123 = true := Eq.refl true
theorem clean01_vst_chk_603 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 65895 121 = true := Eq.refl true
theorem clean01_vst_chk_607 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 66369 125 = true := Eq.refl true
theorem clean01_vst_chk_611 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 66864 101 = true := Eq.refl true
theorem clean01_vst_chk_615 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 67342 153 = true := Eq.refl true
theorem clean01_vst_chk_619 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 67867 161 = true := Eq.refl true
theorem clean01_vst_chk_623 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 68421 123 = true := Eq.refl true
theorem clean01_vst_chk_627 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 68937 137 = true := Eq.refl true
theorem clean01_vst_chk_631 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 69487 111 = true := Eq.refl true
theorem clean01_vst_chk_635 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 70052 156 = true := Eq.refl true
theorem clean01_vst_chk_639 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 70606 132 = true := Eq.refl true
theorem clean01_vst_chk_643 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 71141 113 = true := Eq.refl true
theorem clean01_vst_chk_647 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 71629 150 = true := Eq.refl true
theorem clean01_vst_chk_651 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 72166 163 = true := Eq.refl true
theorem clean01_vst_chk_655 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 72739 145 = true := Eq.refl true
theorem clean01_vst_chk_659 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 73282 116 = true := Eq.refl true
theorem clean01_vst_chk_663 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 73768 157 = true := Eq.refl true
theorem clean01_vst_chk_667 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 74345 145 = true := Eq.refl true
theorem clean01_vst_chk_671 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 74927 127 = true := Eq.refl true
theorem clean01_vst_chk_675 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 75493 119 = true := Eq.refl true
theorem clean01_vst_chk_679 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 76022 139 = true := Eq.refl true
theorem clean01_vst_chk_683 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 76553 158 = true := Eq.refl true
theorem clean01_vst_chk_687 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 77127 169 = true := Eq.refl true
theorem clean01_vst_chk_691 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 77690 151 = true := Eq.refl true
theorem clean01_vst_chk_695 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 78219 137 = true := Eq.refl true
theorem clean01_vst_chk_699 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 78727 150 = true := Eq.refl true
theorem clean01_vst_chk_703 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 79267 136 = true := Eq.refl true
theorem clean01_vst_chk_707 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 79829 144 = true := Eq.refl true
theorem clean01_vst_chk_711 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 80381 144 = true := Eq.refl true
theorem clean01_vst_chk_715 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 80941 137 = true := Eq.refl true
theorem clean01_vst_chk_719 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 81495 122 = true := Eq.refl true
theorem clean01_vst_chk_723 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 82078 139 = true := Eq.refl true
theorem clean01_vst_chk_727 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 82667 158 = true := Eq.refl true
theorem clean01_vst_chk_731 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 83284 149 = true := Eq.refl true
theorem clean01_vst_chk_735 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 83836 135 = true := Eq.refl true
theorem clean01_vst_chk_739 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 84374 125 = true := Eq.refl true
theorem clean01_vst_chk_743 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 84922 123 = true := Eq.refl true
theorem clean01_vst_chk_747 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 85533 180 = true := Eq.refl true
theorem clean01_vst_chk_751 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 86227 142 = true := Eq.refl true
theorem clean01_vst_chk_755 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 86804 142 = true := Eq.refl true
theorem clean01_vst_chk_759 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 87367 149 = true := Eq.refl true
theorem clean01_vst_chk_763 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 87939 133 = true := Eq.refl true
theorem clean01_vst_chk_767 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 88520 167 = true := Eq.refl true
theorem clean01_vst_chk_771 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 89124 145 = true := Eq.refl true
theorem clean01_vst_chk_775 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 89675 158 = true := Eq.refl true
theorem clean01_vst_chk_779 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 90288 139 = true := Eq.refl true
theorem clean01_vst_chk_783 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 90854 117 = true := Eq.refl true
theorem clean01_vst_chk_787 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 91442 146 = true := Eq.refl true
theorem clean01_vst_chk_791 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 92011 114 = true := Eq.refl true
theorem clean01_vst_chk_795 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 92571 152 = true := Eq.refl true
theorem clean01_vst_chk_799 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 93125 150 = true := Eq.refl true
theorem clean01_vst_chk_803 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 93728 149 = true := Eq.refl true
theorem clean01_vst_chk_807 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 94310 147 = true := Eq.refl true
theorem clean01_vst_chk_811 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 94913 142 = true := Eq.refl true
theorem clean01_vst_chk_815 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 95467 157 = true := Eq.refl true
theorem clean01_vst_chk_819 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 96043 150 = true := Eq.refl true
theorem clean01_vst_chk_823 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 96581 263 = true := Eq.refl true
theorem clean01_vst_chk_827 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 97295 143 = true := Eq.refl true
theorem clean01_vst_chk_831 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 97887 134 = true := Eq.refl true
theorem clean01_vst_chk_835 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 98493 162 = true := Eq.refl true
theorem clean01_vst_chk_839 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 99112 147 = true := Eq.refl true
theorem clean01_vst_chk_843 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 99709 142 = true := Eq.refl true
theorem clean01_vst_chk_847 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 100318 156 = true := Eq.refl true
theorem clean01_vst_chk_851 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 100809 129 = true := Eq.refl true
theorem clean01_vst_chk_855 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 101269 140 = true := Eq.refl true
theorem clean01_vst_chk_859 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 101909 143 = true := Eq.refl true
theorem clean01_vst_chk_863 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 102450 134 = true := Eq.refl true
theorem clean01_vst_chk_867 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 103011 127 = true := Eq.refl true
theorem clean01_vst_chk_871 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 103611 122 = true := Eq.refl true
theorem clean01_vst_chk_875 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 104154 140 = true := Eq.refl true
theorem clean01_vst_chk_879 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 104782 131 = true := Eq.refl true
theorem clean01_vst_chk_883 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 105330 147 = true := Eq.refl true
theorem clean01_vst_chk_887 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 105917 136 = true := Eq.refl true
theorem clean01_vst_chk_891 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 106544 140 = true := Eq.refl true
theorem clean01_vst_chk_895 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 107092 136 = true := Eq.refl true
theorem clean01_vst_chk_899 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 107702 145 = true := Eq.refl true
theorem clean01_vst_chk_903 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 108280 148 = true := Eq.refl true
theorem clean01_vst_chk_907 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 108878 143 = true := Eq.refl true
theorem clean01_vst_chk_911 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 109441 151 = true := Eq.refl true
theorem clean01_vst_chk_915 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 110069 120 = true := Eq.refl true
theorem clean01_vst_chk_919 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 110641 152 = true := Eq.refl true
theorem clean01_vst_chk_923 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 111232 145 = true := Eq.refl true
theorem clean01_vst_chk_927 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 111823 141 = true := Eq.refl true
theorem clean01_vst_chk_931 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 112427 131 = true := Eq.refl true
theorem clean01_vst_chk_935 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 112946 139 = true := Eq.refl true
theorem clean01_vst_chk_939 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 113522 141 = true := Eq.refl true
theorem clean01_vst_chk_943 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 114104 146 = true := Eq.refl true
theorem clean01_vst_chk_947 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 114711 153 = true := Eq.refl true
theorem clean01_vst_chk_951 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 115271 129 = true := Eq.refl true
theorem clean01_vst_chk_955 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 115911 137 = true := Eq.refl true
theorem clean01_vst_chk_959 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 116524 140 = true := Eq.refl true
theorem clean01_vst_chk_963 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 117098 148 = true := Eq.refl true
theorem clean01_vst_chk_967 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 117836 134 = true := Eq.refl true
theorem clean01_vst_chk_971 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 118387 146 = true := Eq.refl true
theorem clean01_vst_chk_975 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 118930 154 = true := Eq.refl true
theorem clean01_vst_chk_979 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 119741 192 = true := Eq.refl true
theorem clean01_vst_chk_983 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 120463 151 = true := Eq.refl true
theorem clean01_vst_chk_987 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 121108 156 = true := Eq.refl true
theorem clean01_vst_chk_991 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 121796 240 = true := Eq.refl true
theorem clean01_pe_chk_3 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 358 123 = true := Eq.refl true
theorem clean01_pe_chk_7 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 815 121 = true := Eq.refl true
theorem clean01_pe_chk_11 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1221 92 = true := Eq.refl true
theorem clean01_pe_chk_15 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1563 106 = true := Eq.refl true
theorem clean01_pe_chk_19 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1960 78 = true := Eq.refl true
theorem clean01_pe_chk_23 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2284 80 = true := Eq.refl true
theorem clean01_pe_chk_27 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2623 100 = true := Eq.refl true
theorem clean01_pe_chk_31 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2982 104 = true := Eq.refl true
theorem clean01_pe_chk_35 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 3396 254 = true := Eq.refl true
theorem clean01_pe_chk_39 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 4018 89 = true := Eq.refl true
theorem clean01_pe_chk_43 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 4401 99 = true := Eq.refl true
theorem clean01_pe_chk_47 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 4771 100 = true := Eq.refl true
theorem clean01_pe_chk_51 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 5281 112 = true := Eq.refl true
theorem clean01_pe_chk_55 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 5727 97 = true := Eq.refl true
theorem clean01_pe_chk_59 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 6100 82 = true := Eq.refl true
theorem clean01_pe_chk_63 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 6604 117 = true := Eq.refl true
theorem clean01_pe_chk_67 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 7051 93 = true := Eq.refl true
theorem clean01_pe_chk_71 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 7420 95 = true := Eq.refl true
theorem clean01_pe_chk_75 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 7978 99 = true := Eq.refl true
theorem clean01_pe_chk_79 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8351 95 = true := Eq.refl true
theorem clean01_pe_chk_83 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8661 87 = true := Eq.refl true
theorem clean01_pe_chk_87 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9039 102 = true := Eq.refl true
theorem clean01_pe_chk_91 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9422 73 = true := Eq.refl true
theorem clean01_pe_chk_95 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9680 52 = true := Eq.refl true
theorem clean01_pe_chk_99 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9933 83 = true := Eq.refl true
theorem clean01_pe_chk_103 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 10386 136 = true := Eq.refl true
theorem clean01_pe_chk_107 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 10859 100 = true := Eq.refl true
theorem clean01_pe_chk_111 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 11334 109 = true := Eq.refl true
theorem clean01_pe_chk_115 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 11688 147 = true := Eq.refl true
theorem clean01_pe_chk_119 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 12233 84 = true := Eq.refl true
theorem clean01_pe_chk_123 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 12676 132 = true := Eq.refl true
theorem clean01_pe_chk_127 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 13107 73 = true := Eq.refl true
theorem clean01_pe_chk_131 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 13701 144 = true := Eq.refl true
theorem clean01_pe_chk_135 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 14280 199 = true := Eq.refl true
theorem clean01_pe_chk_139 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 14774 95 = true := Eq.refl true
theorem clean01_pe_chk_143 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 15074 69 = true := Eq.refl true
theorem clean01_pe_chk_147 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 15485 149 = true := Eq.refl true
theorem clean01_pe_chk_151 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 15954 91 = true := Eq.refl true
theorem clean01_pe_chk_155 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16281 88 = true := Eq.refl true
theorem clean01_pe_chk_159 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16722 84 = true := Eq.refl true
theorem clean01_pe_chk_163 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17011 57 = true := Eq.refl true
theorem clean01_pe_chk_167 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17374 63 = true := Eq.refl true
theorem clean01_pe_chk_171 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17642 59 = true := Eq.refl true
theorem clean01_pe_chk_175 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17870 50 = true := Eq.refl true
theorem clean01_pe_chk_179 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18119 109 = true := Eq.refl true
theorem clean01_pe_chk_183 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18487 78 = true := Eq.refl true
theorem clean01_pe_chk_187 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18754 50 = true := Eq.refl true
theorem clean01_pe_chk_191 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18968 56 = true := Eq.refl true
theorem clean01_pe_chk_195 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19207 88 = true := Eq.refl true
theorem clean01_pe_chk_199 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19594 83 = true := Eq.refl true
theorem clean01_pe_chk_203 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19896 61 = true := Eq.refl true
theorem clean01_pe_chk_207 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 20150 77 = true := Eq.refl true
theorem clean01_pe_chk_211 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 20469 156 = true := Eq.refl true
theorem clean01_pe_chk_215 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21025 100 = true := Eq.refl true
theorem clean01_pe_chk_219 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21452 128 = true := Eq.refl true
theorem clean01_pe_chk_223 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21750 63 = true := Eq.refl true
theorem clean01_pe_chk_227 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21982 53 = true := Eq.refl true
theorem clean01_pe_chk_231 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22196 44 = true := Eq.refl true
theorem clean01_pe_chk_235 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22436 181 = true := Eq.refl true
theorem clean01_pe_chk_239 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22985 163 = true := Eq.refl true
theorem clean01_pe_chk_243 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 23473 71 = true := Eq.refl true
theorem clean01_pe_chk_247 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 23788 151 = true := Eq.refl true
theorem clean01_pe_chk_251 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 24256 101 = true := Eq.refl true
theorem clean01_pe_chk_255 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 24772 84 = true := Eq.refl true
theorem clean01_pe_chk_259 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25207 88 = true := Eq.refl true
theorem clean01_pe_chk_263 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25535 73 = true := Eq.refl true
theorem clean01_pe_chk_267 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25914 81 = true := Eq.refl true
theorem clean01_pe_chk_271 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26180 63 = true := Eq.refl true
theorem clean01_pe_chk_275 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26398 118 = true := Eq.refl true
theorem clean01_pe_chk_279 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26889 89 = true := Eq.refl true
theorem clean01_pe_chk_283 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27229 81 = true := Eq.refl true
theorem clean01_pe_chk_287 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27589 67 = true := Eq.refl true
theorem clean01_pe_chk_291 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27863 130 = true := Eq.refl true
theorem clean01_pe_chk_295 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 28293 169 = true := Eq.refl true
theorem clean01_pe_chk_299 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 28747 126 = true := Eq.refl true
theorem clean01_pe_chk_303 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29151 67 = true := Eq.refl true
theorem clean01_pe_chk_307 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29420 108 = true := Eq.refl true
theorem clean01_pe_chk_311 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29825 62 = true := Eq.refl true
theorem clean01_pe_chk_315 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30101 83 = true := Eq.refl true
theorem clean01_pe_chk_319 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30373 71 = true := Eq.refl true
theorem clean01_pe_chk_323 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30633 86 = true := Eq.refl true
theorem clean01_pe_chk_327 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30943 55 = true := Eq.refl true
theorem clean01_pe_chk_331 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31253 81 = true := Eq.refl true
theorem clean01_pe_chk_335 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31547 131 = true := Eq.refl true
theorem clean01_pe_chk_339 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31924 75 = true := Eq.refl true
theorem clean01_pe_chk_343 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 32331 90 = true := Eq.refl true
theorem clean01_pe_chk_347 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 32704 115 = true := Eq.refl true
theorem clean01_pe_chk_351 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33061 91 = true := Eq.refl true
theorem clean01_pe_chk_355 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33397 86 = true := Eq.refl true
theorem clean01_pe_chk_359 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33801 94 = true := Eq.refl true
theorem clean01_pe_chk_363 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34144 92 = true := Eq.refl true
theorem clean01_pe_chk_367 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34498 101 = true := Eq.refl true
theorem clean01_pe_chk_371 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34900 96 = true := Eq.refl true
theorem clean01_pe_chk_375 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35297 74 = true := Eq.refl true
theorem clean01_pe_chk_379 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35635 93 = true := Eq.refl true
theorem clean01_pe_chk_383 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35934 74 = true := Eq.refl true
theorem clean01_pe_chk_387 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36348 70 = true := Eq.refl true
theorem clean01_pe_chk_391 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36646 71 = true := Eq.refl true
theorem clean01_pe_chk_395 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36904 56 = true := Eq.refl true
theorem clean01_pe_chk_399 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 37246 150 = true := Eq.refl true
theorem clean01_pe_chk_403 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 37912 84 = true := Eq.refl true
theorem clean01_pe_chk_407 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 38236 71 = true := Eq.refl true
theorem clean01_pe_chk_411 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 38630 115 = true := Eq.refl true
theorem clean01_pe_chk_415 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 39025 137 = true := Eq.refl true
theorem clean01_pe_chk_419 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 39437 80 = true := Eq.refl true
theorem clean01_pe_chk_423 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 39852 79 = true := Eq.refl true
theorem clean01_pe_chk_427 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 40150 109 = true := Eq.refl true
theorem clean01_pe_chk_431 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 40563 170 = true := Eq.refl true
theorem clean01_pe_chk_435 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 41041 147 = true := Eq.refl true
theorem clean01_pe_chk_439 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 41523 104 = true := Eq.refl true
theorem clean01_pe_chk_443 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 41907 106 = true := Eq.refl true
theorem clean01_pe_chk_447 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42289 76 = true := Eq.refl true
theorem clean01_pe_chk_451 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42617 125 = true := Eq.refl true
theorem clean01_pe_chk_455 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43007 112 = true := Eq.refl true
theorem clean01_pe_chk_459 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43404 85 = true := Eq.refl true
theorem clean01_pe_chk_463 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43699 154 = true := Eq.refl true
theorem clean01_pe_chk_467 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44133 74 = true := Eq.refl true
theorem clean01_pe_chk_471 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44446 133 = true := Eq.refl true
theorem clean01_pe_chk_475 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44828 69 = true := Eq.refl true
theorem clean01_pe_chk_479 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 45157 70 = true := Eq.refl true
theorem clean01_pe_chk_483 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 45506 112 = true := Eq.refl true
theorem clean01_pe_chk_487 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 46020 101 = true := Eq.refl true
theorem clean01_pe_chk_491 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 46446 87 = true := Eq.refl true
theorem clean01_pe_chk_495 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 46879 234 = true := Eq.refl true
theorem clean01_pe_chk_499 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 47345 82 = true := Eq.refl true
theorem clean01_pe_chk_503 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 47764 95 = true := Eq.refl true
theorem clean01_pe_chk_507 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 48408 161 = true := Eq.refl true
theorem clean01_pe_chk_511 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 49155 247 = true := Eq.refl true
theorem clean01_node_chk_3 : checkRangeFast (clean01_checkNodeAll) 1304 437 = true := Eq.refl true
theorem clean01_node_chk_7 : checkRangeFast (clean01_checkNodeAll) 3047 435 = true := Eq.refl true
theorem clean01_node_chk_11 : checkRangeFast (clean01_checkNodeAll) 4903 437 = true := Eq.refl true
theorem clean01_node_chk_15 : checkRangeFast (clean01_checkNodeAll) 6705 775 = true := Eq.refl true
theorem clean01_node_chk_19 : checkRangeFast (clean01_checkNodeAll) 9629 470 = true := Eq.refl true
theorem clean01_node_chk_23 : checkRangeFast (clean01_checkNodeAll) 13041 435 = true := Eq.refl true
theorem clean01_node_chk_27 : checkRangeFast (clean01_checkNodeAll) 14789 524 = true := Eq.refl true
theorem clean01_node_chk_31 : checkRangeFast (clean01_checkNodeAll) 18095 435 = true := Eq.refl true
theorem clean01_node_chk_35 : checkRangeFast (clean01_checkNodeAll) 21622 889 = true := Eq.refl true
theorem clean01_node_chk_39 : checkRangeFast (clean01_checkNodeAll) 24994 993 = true := Eq.refl true
theorem clean01_node_chk_43 : checkRangeFast (clean01_checkNodeAll) 27793 2212 = true := Eq.refl true
theorem clean01_node_chk_47 : checkRangeFast (clean01_checkNodeAll) 31924 1912 = true := Eq.refl true
theorem clean01_node_chk_51 : checkRangeFast (clean01_checkNodeAll) 36049 1421 = true := Eq.refl true
theorem clean01_node_chk_55 : checkRangeFast (clean01_checkNodeAll) 40179 915 = true := Eq.refl true
theorem clean01_node_chk_59 : checkRangeFast (clean01_checkNodeAll) 44654 777 = true := Eq.refl true
theorem clean01_node_chk_63 : checkRangeFast (clean01_checkNodeAll) 48923 767 = true := Eq.refl true
theorem clean01_node_chk_67 : checkRangeFast (clean01_checkNodeAll) 53187 767 = true := Eq.refl true
theorem clean01_node_chk_71 : checkRangeFast (clean01_checkNodeAll) 57453 763 = true := Eq.refl true
theorem clean01_node_chk_75 : checkRangeFast (clean01_checkNodeAll) 61718 759 = true := Eq.refl true
theorem clean01_node_chk_79 : checkRangeFast (clean01_checkNodeAll) 65984 746 = true := Eq.refl true
theorem clean01_node_chk_83 : checkRangeFast (clean01_checkNodeAll) 70250 741 = true := Eq.refl true
theorem clean01_node_chk_87 : checkRangeFast (clean01_checkNodeAll) 74520 735 = true := Eq.refl true
theorem clean01_node_chk_91 : checkRangeFast (clean01_checkNodeAll) 78785 733 = true := Eq.refl true
theorem clean01_node_chk_95 : checkRangeFast (clean01_checkNodeAll) 83049 729 = true := Eq.refl true
theorem clean01_node_chk_99 : checkRangeFast (clean01_checkNodeAll) 87316 725 = true := Eq.refl true
theorem clean01_node_chk_103 : checkRangeFast (clean01_checkNodeAll) 91580 726 = true := Eq.refl true
theorem clean01_node_chk_107 : checkRangeFast (clean01_checkNodeAll) 95498 698 = true := Eq.refl true
theorem clean01_node_chk_111 : checkRangeFast (clean01_checkNodeAll) 99972 706 = true := Eq.refl true
theorem clean01_node_chk_115 : checkRangeFast (clean01_checkNodeAll) 103636 476 = true := Eq.refl true
theorem clean01_node_chk_119 : checkRangeFast (clean01_checkNodeAll) 107349 664 = true := Eq.refl true
theorem clean01_node_chk_123 : checkRangeFast (clean01_checkNodeAll) 111536 625 = true := Eq.refl true
theorem clean01_node_chk_127 : checkRangeFast (clean01_checkNodeAll) 115861 763 = true := Eq.refl true
theorem clean01_node_chk_131 : checkRangeFast (clean01_checkNodeAll) 120132 872 = true := Eq.refl true
theorem clean01_node_chk_135 : checkRangeFast (clean01_checkNodeAll) 124433 565 = true := Eq.refl true
theorem clean01_node_chk_139 : checkRangeFast (clean01_checkNodeAll) 128474 459 = true := Eq.refl true
theorem clean01_node_chk_143 : checkRangeFast (clean01_checkNodeAll) 132139 1002 = true := Eq.refl true
theorem clean01_node_chk_147 : checkRangeFast (clean01_checkNodeAll) 135826 1482 = true := Eq.refl true
theorem clean01_node_chk_151 : checkRangeFast (clean01_checkNodeAll) 139578 2163 = true := Eq.refl true
theorem clean01_node_chk_155 : checkRangeFast (clean01_checkNodeAll) 144967 1375 = true := Eq.refl true
theorem clean01_node_chk_159 : checkRangeFast (clean01_checkNodeAll) 150030 841 = true := Eq.refl true
theorem clean01_node_chk_163 : checkRangeFast (clean01_checkNodeAll) 154624 831 = true := Eq.refl true
theorem clean01_node_chk_167 : checkRangeFast (clean01_checkNodeAll) 159224 817 = true := Eq.refl true
theorem clean01_node_chk_171 : checkRangeFast (clean01_checkNodeAll) 163365 1031 = true := Eq.refl true
theorem clean01_node_chk_175 : checkRangeFast (clean01_checkNodeAll) 168596 1380 = true := Eq.refl true
theorem clean01_node_chk_179 : checkRangeFast (clean01_checkNodeAll) 173619 2021 = true := Eq.refl true
theorem clean01_node_chk_183 : checkRangeFast (clean01_checkNodeAll) 177613 2239 = true := Eq.refl true
theorem clean01_node_chk_187 : checkRangeFast (clean01_checkNodeAll) 183082 1766 = true := Eq.refl true
theorem clean01_node_chk_191 : checkRangeFast (clean01_checkNodeAll) 189119 1027 = true := Eq.refl true
theorem clean01_node_chk_195 : checkRangeFast (clean01_checkNodeAll) 194418 1412 = true := Eq.refl true
theorem clean01_node_chk_199 : checkRangeFast (clean01_checkNodeAll) 200132 1838 = true := Eq.refl true
theorem clean01_node_chk_203 : checkRangeFast (clean01_checkNodeAll) 206165 1034 = true := Eq.refl true
theorem clean01_node_chk_207 : checkRangeFast (clean01_checkNodeAll) 212148 2100 = true := Eq.refl true
theorem clean01_node_chk_211 : checkRangeFast (clean01_checkNodeAll) 219710 1398 = true := Eq.refl true
theorem clean01_node_chk_215 : checkRangeFast (clean01_checkNodeAll) 226604 734 = true := Eq.refl true
theorem clean01_node_chk_219 : checkRangeFast (clean01_checkNodeAll) 228781 2020 = true := Eq.refl true
theorem clean01_node_chk_223 : checkRangeFast (clean01_checkNodeAll) 235050 1383 = true := Eq.refl true
theorem clean01_node_chk_227 : checkRangeFast (clean01_checkNodeAll) 240236 840 = true := Eq.refl true
theorem clean01_node_chk_231 : checkRangeFast (clean01_checkNodeAll) 245730 2677 = true := Eq.refl true
theorem clean01_node_chk_235 : checkRangeFast (clean01_checkNodeAll) 251716 1240 = true := Eq.refl true
theorem clean01_node_chk_239 : checkRangeFast (clean01_checkNodeAll) 257036 855 = true := Eq.refl true
theorem clean01_node_chk_243 : checkRangeFast (clean01_checkNodeAll) 261999 815 = true := Eq.refl true
theorem clean01_node_chk_247 : checkRangeFast (clean01_checkNodeAll) 266044 820 = true := Eq.refl true
theorem clean01_node_chk_251 : checkRangeFast (clean01_checkNodeAll) 271630 2113 = true := Eq.refl true
theorem clean01_node_chk_255 : checkRangeFast (clean01_checkNodeAll) 279163 2071 = true := Eq.refl true
theorem clean01_node_chk_259 : checkRangeFast (clean01_checkNodeAll) 286734 634 = true := Eq.refl true
theorem clean01_node_chk_263 : checkRangeFast (clean01_checkNodeAll) 294231 1953 = true := Eq.refl true
theorem clean01_node_chk_267 : checkRangeFast (clean01_checkNodeAll) 302524 2111 = true := Eq.refl true
theorem clean01_node_chk_271 : checkRangeFast (clean01_checkNodeAll) 310804 2368 = true := Eq.refl true
theorem clean01_node_chk_275 : checkRangeFast (clean01_checkNodeAll) 319438 2351 = true := Eq.refl true
theorem clean01_node_chk_279 : checkRangeFast (clean01_checkNodeAll) 326403 860 = true := Eq.refl true
theorem clean01_node_chk_283 : checkRangeFast (clean01_checkNodeAll) 331527 2526 = true := Eq.refl true
theorem clean01_node_chk_287 : checkRangeFast (clean01_checkNodeAll) 337962 1781 = true := Eq.refl true
theorem clean01_node_chk_291 : checkRangeFast (clean01_checkNodeAll) 346867 1465 = true := Eq.refl true
theorem clean01_node_chk_295 : checkRangeFast (clean01_checkNodeAll) 355447 874 = true := Eq.refl true
theorem clean01_node_chk_299 : checkRangeFast (clean01_checkNodeAll) 362079 2345 = true := Eq.refl true
theorem clean01_node_chk_303 : checkRangeFast (clean01_checkNodeAll) 372579 2406 = true := Eq.refl true
theorem clean01_node_chk_307 : checkRangeFast (clean01_checkNodeAll) 382655 2804 = true := Eq.refl true
theorem clean01_node_chk_311 : checkRangeFast (clean01_checkNodeAll) 393318 2367 = true := Eq.refl true
theorem clean01_node_chk_315 : checkRangeFast (clean01_checkNodeAll) 403457 2993 = true := Eq.refl true
theorem clean01_node_chk_319 : checkRangeFast (clean01_checkNodeAll) 414116 2367 = true := Eq.refl true
theorem clean01_node_chk_323 : checkRangeFast (clean01_checkNodeAll) 424316 2888 = true := Eq.refl true
theorem clean01_node_chk_327 : checkRangeFast (clean01_checkNodeAll) 434935 2367 = true := Eq.refl true
theorem clean01_node_chk_331 : checkRangeFast (clean01_checkNodeAll) 445445 2624 = true := Eq.refl true
theorem clean01_node_chk_335 : checkRangeFast (clean01_checkNodeAll) 455883 2574 = true := Eq.refl true
theorem clean01_node_chk_339 : checkRangeFast (clean01_checkNodeAll) 466690 2252 = true := Eq.refl true
theorem clean01_node_chk_343 : checkRangeFast (clean01_checkNodeAll) 476595 2990 = true := Eq.refl true
theorem clean01_node_chk_347 : checkRangeFast (clean01_checkNodeAll) 487859 2613 = true := Eq.refl true
theorem clean01_node_chk_351 : checkRangeFast (clean01_checkNodeAll) 498544 2758 = true := Eq.refl true
theorem clean01_node_chk_355 : checkRangeFast (clean01_checkNodeAll) 509637 2575 = true := Eq.refl true
theorem clean01_node_chk_359 : checkRangeFast (clean01_checkNodeAll) 520552 2674 = true := Eq.refl true
theorem clean01_node_chk_363 : checkRangeFast (clean01_checkNodeAll) 531505 2992 = true := Eq.refl true
theorem clean01_node_chk_367 : checkRangeFast (clean01_checkNodeAll) 542837 2674 = true := Eq.refl true
theorem clean01_node_chk_371 : checkRangeFast (clean01_checkNodeAll) 553782 2933 = true := Eq.refl true
theorem clean01_node_chk_375 : checkRangeFast (clean01_checkNodeAll) 565408 2947 = true := Eq.refl true
theorem clean01_node_chk_379 : checkRangeFast (clean01_checkNodeAll) 577075 2913 = true := Eq.refl true
theorem clean01_node_chk_383 : checkRangeFast (clean01_checkNodeAll) 588703 2862 = true := Eq.refl true
theorem clean01_node_chk_387 : checkRangeFast (clean01_checkNodeAll) 600380 2991 = true := Eq.refl true
theorem clean01_node_chk_391 : checkRangeFast (clean01_checkNodeAll) 612075 2912 = true := Eq.refl true
theorem clean01_vext_chk_3 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 169 54 = true := Eq.refl true
theorem clean01_vext_chk_7 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 413 100 = true := Eq.refl true
theorem clean01_vext_chk_11 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 923 243 = true := Eq.refl true
theorem clean01_vext_chk_15 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 1482 97 = true := Eq.refl true
theorem clean01_vext_chk_19 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 2071 73 = true := Eq.refl true
theorem clean01_vext_chk_23 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 2394 80 = true := Eq.refl true
theorem clean01_vext_chk_27 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 2794 176 = true := Eq.refl true
theorem clean01_vext_chk_31 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 3401 92 = true := Eq.refl true
theorem clean01_vext_chk_35 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 3789 88 = true := Eq.refl true
theorem clean01_vext_chk_39 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 4222 247 = true := Eq.refl true
theorem clean01_vext_chk_43 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 5252 188 = true := Eq.refl true
theorem clean01_vext_chk_47 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 6047 215 = true := Eq.refl true
theorem clean01_vext_chk_51 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 6894 228 = true := Eq.refl true
theorem clean01_vext_chk_55 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 7766 227 = true := Eq.refl true
theorem clean01_vext_chk_59 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 8625 229 = true := Eq.refl true
theorem clean01_vext_chk_63 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 9455 190 = true := Eq.refl true
theorem clean01_vext_chk_67 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 10219 229 = true := Eq.refl true
theorem clean01_vext_chk_71 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 11199 202 = true := Eq.refl true
theorem clean01_vext_chk_75 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 12104 524 = true := Eq.refl true
theorem clean01_vext_chk_79 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 13695 73 = true := Eq.refl true
theorem clean01_vext_chk_83 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 14048 137 = true := Eq.refl true
theorem clean01_vext_chk_87 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 14748 225 = true := Eq.refl true
theorem clean01_vext_chk_91 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 15461 142 = true := Eq.refl true
theorem clean01_vext_chk_95 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 16106 154 = true := Eq.refl true
theorem clean01_vext_chk_99 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 16566 133 = true := Eq.refl true
theorem clean01_vext_chk_103 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 17337 237 = true := Eq.refl true
theorem clean01_vext_chk_107 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 18155 192 = true := Eq.refl true
theorem clean01_vext_chk_111 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 18926 200 = true := Eq.refl true
theorem clean01_vext_chk_115 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 19564 152 = true := Eq.refl true
theorem clean01_vext_chk_119 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 20381 170 = true := Eq.refl true
theorem clean01_vext_chk_123 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 21263 138 = true := Eq.refl true
theorem clean01_vext_chk_127 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 22058 205 = true := Eq.refl true
theorem clean01_vext_chk_131 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 22781 160 = true := Eq.refl true
theorem clean01_vext_chk_135 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 23523 173 = true := Eq.refl true
theorem clean01_vext_chk_139 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 24307 181 = true := Eq.refl true
theorem clean01_vext_chk_143 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 26054 194 = true := Eq.refl true
theorem clean01_vext_chk_147 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 26676 151 = true := Eq.refl true
theorem clean01_vext_chk_151 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 27544 271 = true := Eq.refl true
theorem clean01_vext_chk_155 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 28308 159 = true := Eq.refl true
theorem clean01_vext_chk_159 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 29027 305 = true := Eq.refl true
theorem clean01_vext_chk_163 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 30028 166 = true := Eq.refl true
theorem clean01_vext_chk_167 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 30861 201 = true := Eq.refl true
theorem clean01_vext_chk_171 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 31745 355 = true := Eq.refl true
theorem clean01_vext_chk_175 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 32723 189 = true := Eq.refl true
theorem clean01_vext_chk_179 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 33355 184 = true := Eq.refl true
theorem clean01_vext_chk_183 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 34282 242 = true := Eq.refl true
theorem clean01_vext_chk_187 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 35182 346 = true := Eq.refl true
theorem clean01_vext_chk_191 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 36515 313 = true := Eq.refl true
theorem clean01_vext_chk_195 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 37506 206 = true := Eq.refl true
theorem clean01_vext_chk_199 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 38206 219 = true := Eq.refl true
theorem clean01_vext_chk_203 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 39089 353 = true := Eq.refl true
theorem clean01_vext_chk_207 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 40262 199 = true := Eq.refl true
theorem clean01_vext_chk_211 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 41024 136 = true := Eq.refl true
theorem clean01_vext_chk_215 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 42019 243 = true := Eq.refl true
theorem clean01_vext_chk_219 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 42887 150 = true := Eq.refl true
theorem clean01_vext_chk_223 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 43582 270 = true := Eq.refl true
theorem clean01_vext_chk_227 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 44588 228 = true := Eq.refl true
theorem clean01_vext_chk_231 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 45494 137 = true := Eq.refl true
theorem clean01_vext_chk_235 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 46049 149 = true := Eq.refl true
theorem clean01_vext_chk_239 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 46508 116 = true := Eq.refl true
theorem clean01_vext_chk_243 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 47150 182 = true := Eq.refl true
theorem clean01_vext_chk_247 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 47989 248 = true := Eq.refl true
theorem clean01_vext_chk_251 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 49178 220 = true := Eq.refl true
theorem clean01_vext_chk_255 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 50338 224 = true := Eq.refl true
theorem clean01_vext_chk_259 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 51191 206 = true := Eq.refl true
theorem clean01_vext_chk_263 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 51905 124 = true := Eq.refl true
theorem clean01_vext_chk_267 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 52830 296 = true := Eq.refl true
theorem clean01_vext_chk_271 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 54170 326 = true := Eq.refl true
theorem clean01_vext_chk_275 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 55445 239 = true := Eq.refl true
theorem clean01_vext_chk_279 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 56371 236 = true := Eq.refl true
theorem clean01_vext_chk_283 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 57677 236 = true := Eq.refl true
theorem clean01_vext_chk_287 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 58613 314 = true := Eq.refl true
theorem clean01_vext_chk_291 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 60135 429 = true := Eq.refl true
theorem clean01_vext_chk_295 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 61460 286 = true := Eq.refl true
theorem clean01_vext_chk_299 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 62467 287 = true := Eq.refl true
theorem clean01_vext_chk_303 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 63536 320 = true := Eq.refl true
theorem clean01_vext_chk_307 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 64484 246 = true := Eq.refl true
theorem clean01_vext_chk_311 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 65643 239 = true := Eq.refl true
theorem clean01_vext_chk_315 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 66852 414 = true := Eq.refl true
theorem clean01_vext_chk_319 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 67960 196 = true := Eq.refl true
theorem clean01_vext_chk_323 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 69068 294 = true := Eq.refl true
theorem clean01_vext_chk_327 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 70266 223 = true := Eq.refl true
theorem clean01_vext_chk_331 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 71132 517 = true := Eq.refl true
theorem clean01_vext_chk_335 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 72640 200 = true := Eq.refl true
theorem clean01_vext_chk_339 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 74113 282 = true := Eq.refl true
theorem clean01_vext_chk_343 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 75519 370 = true := Eq.refl true
theorem clean01_vext_chk_347 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 76946 370 = true := Eq.refl true
theorem clean01_vext_chk_351 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 78624 434 = true := Eq.refl true
theorem clean01_vext_chk_355 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 80406 479 = true := Eq.refl true
theorem clean01_vext_chk_359 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 82247 367 = true := Eq.refl true
theorem clean01_vext_chk_363 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 83657 420 = true := Eq.refl true
theorem clean01_vext_chk_367 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 85699 321 = true := Eq.refl true
theorem clean01_vext_chk_371 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 87411 374 = true := Eq.refl true
theorem clean01_vext_chk_375 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 89150 513 = true := Eq.refl true
theorem clean01_vext_chk_379 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 91133 451 = true := Eq.refl true
theorem clean01_vext_chk_383 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 92650 480 = true := Eq.refl true
theorem clean01_vext_chk_387 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 94376 460 = true := Eq.refl true
theorem clean01_vext_chk_391 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 95861 242 = true := Eq.refl true
theorem clean01_vext_chk_395 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 97903 425 = true := Eq.refl true
theorem clean01_vext_chk_399 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 99977 411 = true := Eq.refl true
theorem clean01_vext_chk_403 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 101540 299 = true := Eq.refl true
theorem clean01_vext_chk_407 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 103098 484 = true := Eq.refl true
theorem clean01_vext_chk_411 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 104711 338 = true := Eq.refl true
theorem clean01_vext_chk_415 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 106920 680 = true := Eq.refl true
theorem clean01_vext_chk_419 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 108951 362 = true := Eq.refl true
theorem clean01_vext_chk_423 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 111203 257 = true := Eq.refl true
theorem clean01_vext_chk_427 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 112358 337 = true := Eq.refl true
theorem clean01_vext_chk_431 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 113391 317 = true := Eq.refl true
theorem clean01_vext_chk_435 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 114634 441 = true := Eq.refl true
theorem clean01_vext_chk_439 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 117615 696 = true := Eq.refl true
theorem clean01_vext_chk_443 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 120104 444 = true := Eq.refl true
theorem clean01_vext_chk_447 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 121889 807 = true := Eq.refl true
theorem clean01_init_chk_3 : checkRangeFast (clean01_checkInitOne) 30 10 = true := Eq.refl true
theorem clean01_init_chk_7 : checkRangeFast (clean01_checkInitOne) 70 10 = true := Eq.refl true
theorem clean01_init_chk_11 : checkRangeFast (clean01_checkInitOne) 110 10 = true := Eq.refl true
theorem clean01_init_chk_15 : checkRangeFast (clean01_checkInitOne) 150 10 = true := Eq.refl true
theorem clean01_init_chk_19 : checkRangeFast (clean01_checkInitOne) 190 10 = true := Eq.refl true
theorem clean01_init_chk_23 : checkRangeFast (clean01_checkInitOne) 229 9 = true := Eq.refl true
theorem clean01_edge_chk_3 : checkRangeFast (clean01_checkEdgeOne) 240 80 = true := Eq.refl true
theorem clean01_edge_chk_7 : checkRangeFast (clean01_checkEdgeOne) 560 80 = true := Eq.refl true
theorem clean01_edge_chk_11 : checkRangeFast (clean01_checkEdgeOne) 880 80 = true := Eq.refl true
theorem clean01_edge_chk_15 : checkRangeFast (clean01_checkEdgeOne) 1200 80 = true := Eq.refl true
theorem clean01_edge_chk_19 : checkRangeFast (clean01_checkEdgeOne) 1520 80 = true := Eq.refl true
theorem clean01_edge_chk_23 : checkRangeFast (clean01_checkEdgeOne) 1840 80 = true := Eq.refl true
private theorem clean01_edge_chk_27_a : checkRangeFast (clean01_checkEdgeOne) 2160 20 = true := Eq.refl true
private theorem clean01_edge_chk_27_b : checkRangeFast (clean01_checkEdgeOne) 2180 20 = true := Eq.refl true
private theorem clean01_edge_chk_27_c : checkRangeFast (clean01_checkEdgeOne) 2200 20 = true := Eq.refl true
private theorem clean01_edge_chk_27_d : checkRangeFast (clean01_checkEdgeOne) 2220 20 = true := Eq.refl true
theorem clean01_edge_chk_27 : checkRangeFast (clean01_checkEdgeOne) 2160 80 = true :=
  checkRangeFast_quad clean01_edge_chk_27_a clean01_edge_chk_27_b clean01_edge_chk_27_c clean01_edge_chk_27_d rfl rfl rfl rfl
theorem clean01_edge_chk_31 : checkRangeFast (clean01_checkEdgeOne) 2480 79 = true := Eq.refl true
theorem clean01_edge_chk_35 : checkRangeFast (clean01_checkEdgeOne) 2796 79 = true := Eq.refl true
theorem clean01_edge_chk_39 : checkRangeFast (clean01_checkEdgeOne) 3112 79 = true := Eq.refl true
theorem clean01_edge_chk_43 : checkRangeFast (clean01_checkEdgeOne) 3428 79 = true := Eq.refl true
theorem clean01_edge_chk_47 : checkRangeFast (clean01_checkEdgeOne) 3744 79 = true := Eq.refl true
theorem clean01_edge_chk_51 : checkRangeFast (clean01_checkEdgeOne) 4060 79 = true := Eq.refl true
theorem clean01_edge_chk_55 : checkRangeFast (clean01_checkEdgeOne) 4376 79 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleClean01
