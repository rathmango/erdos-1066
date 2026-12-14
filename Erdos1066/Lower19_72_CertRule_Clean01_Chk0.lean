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

theorem clean01_vecs0 : clean01_vecs.get 0 = .e := rfl
theorem clean01_pools0 : clean01_pools.get 0 = [0] := rfl
theorem clean01_closePool_ok : checkOutPoolI clean01_close0Pool (clean01_outPoolsI.get clean01_closePout) = true := Eq.refl true
theorem clean01_lr_ok : clean01_checkLRClose = true := Eq.refl true
theorem clean01_outPool_chk_0 : checkRangeFast (clean01_checkOutPoolOne) 0 232 = true := Eq.refl true
theorem clean01_outPool_chk_4 : checkRangeFast (clean01_checkOutPoolOne) 928 232 = true := Eq.refl true
theorem clean01_outPool_chk_8 : checkRangeFast (clean01_checkOutPoolOne) 1856 232 = true := Eq.refl true
theorem clean01_exttbl_chk_0 : checkRangeFast (clean01_checkExtTblRow) 0 16 = true := Eq.refl true
theorem clean01_exttbl_chk_4 : checkRangeFast (clean01_checkExtTblRow) 64 16 = true := Eq.refl true
theorem clean01_gMeta_chk_0 : checkRangeFast (clean01_checkGMetaOne) 0 536 = true := Eq.refl true
theorem clean01_gMeta_chk_4 : checkRangeFast (clean01_checkGMetaOne) 2142 535 = true := Eq.refl true
theorem clean01_gTrans_chk_0 : checkRangeFast (clean01_checkGTransOne) 0 390 = true := Eq.refl true
theorem clean01_gTrans_chk_4 : checkRangeFast (clean01_checkGTransOne) 1559 389 = true := Eq.refl true
theorem clean01_gTrans_chk_8 : checkRangeFast (clean01_checkGTransOne) 3115 389 = true := Eq.refl true
theorem clean01_tgt_chk_0 : checkRangeFast (clean01_checkTgtOne) 0 536 = true := Eq.refl true
theorem clean01_tgt_chk_4 : checkRangeFast (clean01_checkTgtOne) 2142 535 = true := Eq.refl true
theorem clean01_stbl_chk_0 : checkRangeFast (checkStepTblRow clean01_stMap clean01_rcps clean01_stepTbl clean01_Ns) 0 8 = true := Eq.refl true
theorem clean01_vst_chk_0 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 0 74 = true := Eq.refl true
theorem clean01_vst_chk_4 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 253 55 = true := Eq.refl true
theorem clean01_vst_chk_8 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 499 61 = true := Eq.refl true
theorem clean01_vst_chk_12 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 715 64 = true := Eq.refl true
theorem clean01_vst_chk_16 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 955 53 = true := Eq.refl true
theorem clean01_vst_chk_20 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1169 49 = true := Eq.refl true
theorem clean01_vst_chk_24 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1437 84 = true := Eq.refl true
theorem clean01_vst_chk_28 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1673 57 = true := Eq.refl true
theorem clean01_vst_chk_32 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 1932 60 = true := Eq.refl true
theorem clean01_vst_chk_36 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2132 52 = true := Eq.refl true
theorem clean01_vst_chk_40 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2422 52 = true := Eq.refl true
theorem clean01_vst_chk_44 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 2671 60 = true := Eq.refl true
theorem clean01_vst_chk_48 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3018 69 = true := Eq.refl true
theorem clean01_vst_chk_52 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3334 62 = true := Eq.refl true
theorem clean01_vst_chk_56 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 3690 77 = true := Eq.refl true
theorem clean01_vst_chk_60 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4066 51 = true := Eq.refl true
theorem clean01_vst_chk_64 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4423 80 = true := Eq.refl true
theorem clean01_vst_chk_68 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 4809 32 = true := Eq.refl true
theorem clean01_vst_chk_72 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 5149 132 = true := Eq.refl true
theorem clean01_vst_chk_76 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 5614 90 = true := Eq.refl true
theorem clean01_vst_chk_80 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 6107 139 = true := Eq.refl true
theorem clean01_vst_chk_84 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 6561 114 = true := Eq.refl true
theorem clean01_vst_chk_88 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 7137 135 = true := Eq.refl true
theorem clean01_vst_chk_92 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 7648 139 = true := Eq.refl true
theorem clean01_vst_chk_96 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 8153 91 = true := Eq.refl true
theorem clean01_vst_chk_100 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 8693 130 = true := Eq.refl true
theorem clean01_vst_chk_104 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 9200 133 = true := Eq.refl true
theorem clean01_vst_chk_108 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 9710 115 = true := Eq.refl true
theorem clean01_vst_chk_112 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 10223 83 = true := Eq.refl true
theorem clean01_vst_chk_116 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 10592 93 = true := Eq.refl true
theorem clean01_vst_chk_120 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 11012 172 = true := Eq.refl true
theorem clean01_vst_chk_124 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 11567 123 = true := Eq.refl true
theorem clean01_vst_chk_128 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 12074 165 = true := Eq.refl true
theorem clean01_vst_chk_132 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 12641 112 = true := Eq.refl true
theorem clean01_vst_chk_136 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13185 149 = true := Eq.refl true
theorem clean01_vst_chk_140 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13690 43 = true := Eq.refl true
theorem clean01_vst_chk_144 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 13858 66 = true := Eq.refl true
theorem clean01_vst_chk_148 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14102 65 = true := Eq.refl true
theorem clean01_vst_chk_152 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14348 83 = true := Eq.refl true
theorem clean01_vst_chk_156 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14648 83 = true := Eq.refl true
theorem clean01_vst_chk_160 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 14959 73 = true := Eq.refl true
theorem clean01_vst_chk_164 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15247 123 = true := Eq.refl true
theorem clean01_vst_chk_168 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 15610 101 = true := Eq.refl true
theorem clean01_vst_chk_172 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16012 144 = true := Eq.refl true
theorem clean01_vst_chk_176 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16443 63 = true := Eq.refl true
theorem clean01_vst_chk_180 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16693 80 = true := Eq.refl true
theorem clean01_vst_chk_184 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 16998 58 = true := Eq.refl true
theorem clean01_vst_chk_188 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17343 80 = true := Eq.refl true
theorem clean01_vst_chk_192 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 17692 86 = true := Eq.refl true
theorem clean01_vst_chk_196 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 18080 102 = true := Eq.refl true
theorem clean01_vst_chk_200 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 18511 100 = true := Eq.refl true
theorem clean01_vst_chk_204 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 18926 149 = true := Eq.refl true
theorem clean01_vst_chk_208 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19329 108 = true := Eq.refl true
theorem clean01_vst_chk_212 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19673 62 = true := Eq.refl true
theorem clean01_vst_chk_216 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 19996 93 = true := Eq.refl true
theorem clean01_vst_chk_220 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 20340 127 = true := Eq.refl true
theorem clean01_vst_chk_224 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 20768 73 = true := Eq.refl true
theorem clean01_vst_chk_228 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 21141 114 = true := Eq.refl true
theorem clean01_vst_chk_232 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 21552 110 = true := Eq.refl true
theorem clean01_vst_chk_236 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 21949 133 = true := Eq.refl true
theorem clean01_vst_chk_240 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 22444 134 = true := Eq.refl true
theorem clean01_vst_chk_244 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 22917 134 = true := Eq.refl true
theorem clean01_vst_chk_248 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 23442 89 = true := Eq.refl true
theorem clean01_vst_chk_252 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 23937 107 = true := Eq.refl true
theorem clean01_vst_chk_256 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 24451 109 = true := Eq.refl true
theorem clean01_vst_chk_260 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 24958 98 = true := Eq.refl true
theorem clean01_vst_chk_264 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 25395 137 = true := Eq.refl true
theorem clean01_vst_chk_268 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 25956 142 = true := Eq.refl true
theorem clean01_vst_chk_272 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 26354 94 = true := Eq.refl true
theorem clean01_vst_chk_276 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 26737 79 = true := Eq.refl true
theorem clean01_vst_chk_280 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 27125 120 = true := Eq.refl true
theorem clean01_vst_chk_284 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 27524 113 = true := Eq.refl true
theorem clean01_vst_chk_288 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 27928 96 = true := Eq.refl true
theorem clean01_vst_chk_292 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 28408 121 = true := Eq.refl true
theorem clean01_vst_chk_296 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 28903 109 = true := Eq.refl true
theorem clean01_vst_chk_300 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 29402 109 = true := Eq.refl true
theorem clean01_vst_chk_304 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 29854 141 = true := Eq.refl true
theorem clean01_vst_chk_308 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 30377 102 = true := Eq.refl true
theorem clean01_vst_chk_312 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 30848 98 = true := Eq.refl true
theorem clean01_vst_chk_316 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31160 87 = true := Eq.refl true
theorem clean01_vst_chk_320 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31505 125 = true := Eq.refl true
theorem clean01_vst_chk_324 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 31932 113 = true := Eq.refl true
theorem clean01_vst_chk_328 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 32381 105 = true := Eq.refl true
theorem clean01_vst_chk_332 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 32804 90 = true := Eq.refl true
theorem clean01_vst_chk_336 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 33273 114 = true := Eq.refl true
theorem clean01_vst_chk_340 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 33651 104 = true := Eq.refl true
theorem clean01_vst_chk_344 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 34030 128 = true := Eq.refl true
theorem clean01_vst_chk_348 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 34490 140 = true := Eq.refl true
theorem clean01_vst_chk_352 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 35038 100 = true := Eq.refl true
theorem clean01_vst_chk_356 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 35485 136 = true := Eq.refl true
theorem clean01_vst_chk_360 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 35991 110 = true := Eq.refl true
theorem clean01_vst_chk_364 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 36486 126 = true := Eq.refl true
theorem clean01_vst_chk_368 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 36996 109 = true := Eq.refl true
theorem clean01_vst_chk_372 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 37469 111 = true := Eq.refl true
theorem clean01_vst_chk_376 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 37920 149 = true := Eq.refl true
theorem clean01_vst_chk_380 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 38439 88 = true := Eq.refl true
theorem clean01_vst_chk_384 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 38813 140 = true := Eq.refl true
theorem clean01_vst_chk_388 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 39284 115 = true := Eq.refl true
theorem clean01_vst_chk_392 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 39721 145 = true := Eq.refl true
theorem clean01_vst_chk_396 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 40228 101 = true := Eq.refl true
theorem clean01_vst_chk_400 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 40641 109 = true := Eq.refl true
theorem clean01_vst_chk_404 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 41187 120 = true := Eq.refl true
theorem clean01_vst_chk_408 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 41647 142 = true := Eq.refl true
theorem clean01_vst_chk_412 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 42159 134 = true := Eq.refl true
theorem clean01_vst_chk_416 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 42632 96 = true := Eq.refl true
theorem clean01_vst_chk_420 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 43018 100 = true := Eq.refl true
theorem clean01_vst_chk_424 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 43384 151 = true := Eq.refl true
theorem clean01_vst_chk_428 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 43811 142 = true := Eq.refl true
theorem clean01_vst_chk_432 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 44228 155 = true := Eq.refl true
theorem clean01_vst_chk_436 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 44693 80 = true := Eq.refl true
theorem clean01_vst_chk_440 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 45136 94 = true := Eq.refl true
theorem clean01_vst_chk_444 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 45570 114 = true := Eq.refl true
theorem clean01_vst_chk_448 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 46052 107 = true := Eq.refl true
theorem clean01_vst_chk_452 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 46538 100 = true := Eq.refl true
theorem clean01_vst_chk_456 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 47006 107 = true := Eq.refl true
theorem clean01_vst_chk_460 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 47411 94 = true := Eq.refl true
theorem clean01_vst_chk_464 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 47866 88 = true := Eq.refl true
theorem clean01_vst_chk_468 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 48333 87 = true := Eq.refl true
theorem clean01_vst_chk_472 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 48791 102 = true := Eq.refl true
theorem clean01_vst_chk_476 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 49284 130 = true := Eq.refl true
theorem clean01_vst_chk_480 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 49733 96 = true := Eq.refl true
theorem clean01_vst_chk_484 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 50258 118 = true := Eq.refl true
theorem clean01_vst_chk_488 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 50780 129 = true := Eq.refl true
theorem clean01_vst_chk_492 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 51264 133 = true := Eq.refl true
theorem clean01_vst_chk_496 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 51754 114 = true := Eq.refl true
theorem clean01_vst_chk_500 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 52275 142 = true := Eq.refl true
theorem clean01_vst_chk_504 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 52832 130 = true := Eq.refl true
theorem clean01_vst_chk_508 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 53355 146 = true := Eq.refl true
theorem clean01_vst_chk_512 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 53875 161 = true := Eq.refl true
theorem clean01_vst_chk_516 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 54434 167 = true := Eq.refl true
theorem clean01_vst_chk_520 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 54983 160 = true := Eq.refl true
theorem clean01_vst_chk_524 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 55527 168 = true := Eq.refl true
theorem clean01_vst_chk_528 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 56090 122 = true := Eq.refl true
theorem clean01_vst_chk_532 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 56619 97 = true := Eq.refl true
theorem clean01_vst_chk_536 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 57066 150 = true := Eq.refl true
theorem clean01_vst_chk_540 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 57574 95 = true := Eq.refl true
theorem clean01_vst_chk_544 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 58086 121 = true := Eq.refl true
theorem clean01_vst_chk_548 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 58634 148 = true := Eq.refl true
theorem clean01_vst_chk_552 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 59175 145 = true := Eq.refl true
theorem clean01_vst_chk_556 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 59721 128 = true := Eq.refl true
theorem clean01_vst_chk_560 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 60275 102 = true := Eq.refl true
theorem clean01_vst_chk_564 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 60849 165 = true := Eq.refl true
theorem clean01_vst_chk_568 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 61391 129 = true := Eq.refl true
theorem clean01_vst_chk_572 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 61932 144 = true := Eq.refl true
theorem clean01_vst_chk_576 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 62470 137 = true := Eq.refl true
theorem clean01_vst_chk_580 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 62988 136 = true := Eq.refl true
theorem clean01_vst_chk_584 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 63492 98 = true := Eq.refl true
theorem clean01_vst_chk_588 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 64024 112 = true := Eq.refl true
theorem clean01_vst_chk_592 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 64506 128 = true := Eq.refl true
theorem clean01_vst_chk_596 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 64990 121 = true := Eq.refl true
theorem clean01_vst_chk_600 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 65489 138 = true := Eq.refl true
theorem clean01_vst_chk_604 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 66016 109 = true := Eq.refl true
theorem clean01_vst_chk_608 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 66494 109 = true := Eq.refl true
theorem clean01_vst_chk_612 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 66965 144 = true := Eq.refl true
theorem clean01_vst_chk_616 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 67495 118 = true := Eq.refl true
theorem clean01_vst_chk_620 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 68028 124 = true := Eq.refl true
theorem clean01_vst_chk_624 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 68544 134 = true := Eq.refl true
theorem clean01_vst_chk_628 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 69074 115 = true := Eq.refl true
theorem clean01_vst_chk_632 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 69598 178 = true := Eq.refl true
theorem clean01_vst_chk_636 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 70208 115 = true := Eq.refl true
theorem clean01_vst_chk_640 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 70738 164 = true := Eq.refl true
theorem clean01_vst_chk_644 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 71254 127 = true := Eq.refl true
theorem clean01_vst_chk_648 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 71779 114 = true := Eq.refl true
theorem clean01_vst_chk_652 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 72329 125 = true := Eq.refl true
theorem clean01_vst_chk_656 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 72884 120 = true := Eq.refl true
theorem clean01_vst_chk_660 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 73398 127 = true := Eq.refl true
theorem clean01_vst_chk_664 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 73925 138 = true := Eq.refl true
theorem clean01_vst_chk_668 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 74490 126 = true := Eq.refl true
theorem clean01_vst_chk_672 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 75054 156 = true := Eq.refl true
theorem clean01_vst_chk_676 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 75612 152 = true := Eq.refl true
theorem clean01_vst_chk_680 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 76161 113 = true := Eq.refl true
theorem clean01_vst_chk_684 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 76711 148 = true := Eq.refl true
theorem clean01_vst_chk_688 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 77296 134 = true := Eq.refl true
theorem clean01_vst_chk_692 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 77841 116 = true := Eq.refl true
theorem clean01_vst_chk_696 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 78356 122 = true := Eq.refl true
theorem clean01_vst_chk_700 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 78877 125 = true := Eq.refl true
theorem clean01_vst_chk_704 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 79403 132 = true := Eq.refl true
theorem clean01_vst_chk_708 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 79973 133 = true := Eq.refl true
theorem clean01_vst_chk_712 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 80525 136 = true := Eq.refl true
theorem clean01_vst_chk_716 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 81078 139 = true := Eq.refl true
theorem clean01_vst_chk_720 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 81617 168 = true := Eq.refl true
theorem clean01_vst_chk_724 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 82217 139 = true := Eq.refl true
theorem clean01_vst_chk_728 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 82825 147 = true := Eq.refl true
theorem clean01_vst_chk_732 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 83433 141 = true := Eq.refl true
theorem clean01_vst_chk_736 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 83971 146 = true := Eq.refl true
theorem clean01_vst_chk_740 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 84499 143 = true := Eq.refl true
theorem clean01_vst_chk_744 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 85045 178 = true := Eq.refl true
theorem clean01_vst_chk_748 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 85713 166 = true := Eq.refl true
theorem clean01_vst_chk_752 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 86369 136 = true := Eq.refl true
theorem clean01_vst_chk_756 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 86946 137 = true := Eq.refl true
theorem clean01_vst_chk_760 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 87516 141 = true := Eq.refl true
theorem clean01_vst_chk_764 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 88072 158 = true := Eq.refl true
theorem clean01_vst_chk_768 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 88687 146 = true := Eq.refl true
theorem clean01_vst_chk_772 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 89269 141 = true := Eq.refl true
theorem clean01_vst_chk_776 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 89833 127 = true := Eq.refl true
theorem clean01_vst_chk_780 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 90427 134 = true := Eq.refl true
theorem clean01_vst_chk_784 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 90971 178 = true := Eq.refl true
theorem clean01_vst_chk_788 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 91588 138 = true := Eq.refl true
theorem clean01_vst_chk_792 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 92125 157 = true := Eq.refl true
theorem clean01_vst_chk_796 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 92723 132 = true := Eq.refl true
theorem clean01_vst_chk_800 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 93275 156 = true := Eq.refl true
theorem clean01_vst_chk_804 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 93877 150 = true := Eq.refl true
theorem clean01_vst_chk_808 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 94457 154 = true := Eq.refl true
theorem clean01_vst_chk_812 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 95055 134 = true := Eq.refl true
theorem clean01_vst_chk_816 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 95624 137 = true := Eq.refl true
theorem clean01_vst_chk_820 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 96193 120 = true := Eq.refl true
theorem clean01_vst_chk_824 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 96844 156 = true := Eq.refl true
theorem clean01_vst_chk_828 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 97438 131 = true := Eq.refl true
theorem clean01_vst_chk_832 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 98021 156 = true := Eq.refl true
theorem clean01_vst_chk_836 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 98655 189 = true := Eq.refl true
theorem clean01_vst_chk_840 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 99259 147 = true := Eq.refl true
theorem clean01_vst_chk_844 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 99851 156 = true := Eq.refl true
theorem clean01_vst_chk_848 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 100474 99 = true := Eq.refl true
theorem clean01_vst_chk_852 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 100938 106 = true := Eq.refl true
theorem clean01_vst_chk_856 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 101409 109 = true := Eq.refl true
theorem clean01_vst_chk_860 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 102052 134 = true := Eq.refl true
theorem clean01_vst_chk_864 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 102584 130 = true := Eq.refl true
theorem clean01_vst_chk_868 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 103138 148 = true := Eq.refl true
theorem clean01_vst_chk_872 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 103733 140 = true := Eq.refl true
theorem clean01_vst_chk_876 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 104294 133 = true := Eq.refl true
theorem clean01_vst_chk_880 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 104913 134 = true := Eq.refl true
theorem clean01_vst_chk_884 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 105477 146 = true := Eq.refl true
theorem clean01_vst_chk_888 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 106053 163 = true := Eq.refl true
theorem clean01_vst_chk_892 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 106684 139 = true := Eq.refl true
theorem clean01_vst_chk_896 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 107228 147 = true := Eq.refl true
theorem clean01_vst_chk_900 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 107847 142 = true := Eq.refl true
theorem clean01_vst_chk_904 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 108428 150 = true := Eq.refl true
theorem clean01_vst_chk_908 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 109021 145 = true := Eq.refl true
theorem clean01_vst_chk_912 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 109592 146 = true := Eq.refl true
theorem clean01_vst_chk_916 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 110189 172 = true := Eq.refl true
theorem clean01_vst_chk_920 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 110793 157 = true := Eq.refl true
theorem clean01_vst_chk_924 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 111377 147 = true := Eq.refl true
theorem clean01_vst_chk_928 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 111964 158 = true := Eq.refl true
theorem clean01_vst_chk_932 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 112558 118 = true := Eq.refl true
theorem clean01_vst_chk_936 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 113085 155 = true := Eq.refl true
theorem clean01_vst_chk_940 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 113663 153 = true := Eq.refl true
theorem clean01_vst_chk_944 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 114250 152 = true := Eq.refl true
theorem clean01_vst_chk_948 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 114864 137 = true := Eq.refl true
theorem clean01_vst_chk_952 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 115400 181 = true := Eq.refl true
theorem clean01_vst_chk_956 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 116048 136 = true := Eq.refl true
theorem clean01_vst_chk_960 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 116664 145 = true := Eq.refl true
theorem clean01_vst_chk_964 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 117246 176 = true := Eq.refl true
theorem clean01_vst_chk_968 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 117970 144 = true := Eq.refl true
theorem clean01_vst_chk_972 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 118533 125 = true := Eq.refl true
theorem clean01_vst_chk_976 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 119084 187 = true := Eq.refl true
theorem clean01_vst_chk_980 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 119933 158 = true := Eq.refl true
theorem clean01_vst_chk_984 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 120614 164 = true := Eq.refl true
theorem clean01_vst_chk_988 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 121264 197 = true := Eq.refl true
theorem clean01_vst_chk_992 : checkRangeFast (checkVStepAt clean01_Ns clean01_Nrcp clean01_vecs clean01_stepTbl clean01_vStep) 122036 246 = true := Eq.refl true
theorem clean01_pe_chk_0 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 0 135 = true := Eq.refl true
theorem clean01_pe_chk_4 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 481 96 = true := Eq.refl true
theorem clean01_pe_chk_8 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 936 87 = true := Eq.refl true
theorem clean01_pe_chk_12 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1313 79 = true := Eq.refl true
theorem clean01_pe_chk_16 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 1669 101 = true := Eq.refl true
theorem clean01_pe_chk_20 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2038 92 = true := Eq.refl true
theorem clean01_pe_chk_24 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2364 94 = true := Eq.refl true
theorem clean01_pe_chk_28 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 2723 73 = true := Eq.refl true
theorem clean01_pe_chk_32 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 3086 97 = true := Eq.refl true
theorem clean01_pe_chk_36 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 3650 147 = true := Eq.refl true
theorem clean01_pe_chk_40 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 4107 113 = true := Eq.refl true
theorem clean01_pe_chk_44 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 4500 88 = true := Eq.refl true
theorem clean01_pe_chk_48 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 4871 143 = true := Eq.refl true
theorem clean01_pe_chk_52 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 5393 107 = true := Eq.refl true
theorem clean01_pe_chk_56 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 5824 100 = true := Eq.refl true
theorem clean01_pe_chk_60 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 6182 111 = true := Eq.refl true
theorem clean01_pe_chk_64 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 6721 120 = true := Eq.refl true
theorem clean01_pe_chk_68 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 7144 91 = true := Eq.refl true
theorem clean01_pe_chk_72 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 7515 129 = true := Eq.refl true
theorem clean01_pe_chk_76 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8077 96 = true := Eq.refl true
theorem clean01_pe_chk_80 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8446 72 = true := Eq.refl true
theorem clean01_pe_chk_84 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 8748 55 = true := Eq.refl true
theorem clean01_pe_chk_88 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9141 111 = true := Eq.refl true
theorem clean01_pe_chk_92 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9495 62 = true := Eq.refl true
theorem clean01_pe_chk_96 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 9732 62 = true := Eq.refl true
theorem clean01_pe_chk_100 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 10016 79 = true := Eq.refl true
theorem clean01_pe_chk_104 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 10522 117 = true := Eq.refl true
theorem clean01_pe_chk_108 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 10959 95 = true := Eq.refl true
theorem clean01_pe_chk_112 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 11443 85 = true := Eq.refl true
theorem clean01_pe_chk_116 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 11835 192 = true := Eq.refl true
theorem clean01_pe_chk_120 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 12317 72 = true := Eq.refl true
theorem clean01_pe_chk_124 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 12808 112 = true := Eq.refl true
theorem clean01_pe_chk_128 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 13180 112 = true := Eq.refl true
theorem clean01_pe_chk_132 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 13845 144 = true := Eq.refl true
theorem clean01_pe_chk_136 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 14479 111 = true := Eq.refl true
theorem clean01_pe_chk_140 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 14869 64 = true := Eq.refl true
theorem clean01_pe_chk_144 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 15143 65 = true := Eq.refl true
theorem clean01_pe_chk_148 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 15634 123 = true := Eq.refl true
theorem clean01_pe_chk_152 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16045 77 = true := Eq.refl true
theorem clean01_pe_chk_156 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16369 114 = true := Eq.refl true
theorem clean01_pe_chk_160 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 16806 75 = true := Eq.refl true
theorem clean01_pe_chk_164 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17068 132 = true := Eq.refl true
theorem clean01_pe_chk_168 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17437 75 = true := Eq.refl true
theorem clean01_pe_chk_172 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17701 62 = true := Eq.refl true
theorem clean01_pe_chk_176 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 17920 70 = true := Eq.refl true
theorem clean01_pe_chk_180 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18228 105 = true := Eq.refl true
theorem clean01_pe_chk_184 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18565 68 = true := Eq.refl true
theorem clean01_pe_chk_188 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 18804 56 = true := Eq.refl true
theorem clean01_pe_chk_192 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19024 61 = true := Eq.refl true
theorem clean01_pe_chk_196 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19295 79 = true := Eq.refl true
theorem clean01_pe_chk_200 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19677 92 = true := Eq.refl true
theorem clean01_pe_chk_204 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 19957 61 = true := Eq.refl true
theorem clean01_pe_chk_208 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 20227 58 = true := Eq.refl true
theorem clean01_pe_chk_212 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 20625 141 = true := Eq.refl true
theorem clean01_pe_chk_216 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21125 101 = true := Eq.refl true
theorem clean01_pe_chk_220 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21580 56 = true := Eq.refl true
theorem clean01_pe_chk_224 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 21813 55 = true := Eq.refl true
theorem clean01_pe_chk_228 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22035 63 = true := Eq.refl true
theorem clean01_pe_chk_232 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22240 46 = true := Eq.refl true
theorem clean01_pe_chk_236 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 22617 147 = true := Eq.refl true
theorem clean01_pe_chk_240 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 23148 133 = true := Eq.refl true
theorem clean01_pe_chk_244 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 23544 68 = true := Eq.refl true
theorem clean01_pe_chk_248 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 23939 127 = true := Eq.refl true
theorem clean01_pe_chk_252 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 24357 144 = true := Eq.refl true
theorem clean01_pe_chk_256 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 24856 110 = true := Eq.refl true
theorem clean01_pe_chk_260 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25295 82 = true := Eq.refl true
theorem clean01_pe_chk_264 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25608 97 = true := Eq.refl true
theorem clean01_pe_chk_268 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 25995 71 = true := Eq.refl true
theorem clean01_pe_chk_272 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26243 50 = true := Eq.refl true
theorem clean01_pe_chk_276 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26516 156 = true := Eq.refl true
theorem clean01_pe_chk_280 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 26978 86 = true := Eq.refl true
theorem clean01_pe_chk_284 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27310 113 = true := Eq.refl true
theorem clean01_pe_chk_288 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27656 73 = true := Eq.refl true
theorem clean01_pe_chk_292 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 27993 105 = true := Eq.refl true
theorem clean01_pe_chk_296 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 28462 109 = true := Eq.refl true
theorem clean01_pe_chk_300 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 28873 108 = true := Eq.refl true
theorem clean01_pe_chk_304 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29218 77 = true := Eq.refl true
theorem clean01_pe_chk_308 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29528 106 = true := Eq.refl true
theorem clean01_pe_chk_312 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 29887 50 = true := Eq.refl true
theorem clean01_pe_chk_316 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30184 71 = true := Eq.refl true
theorem clean01_pe_chk_320 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30444 58 = true := Eq.refl true
theorem clean01_pe_chk_324 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30719 79 = true := Eq.refl true
theorem clean01_pe_chk_328 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 30998 69 = true := Eq.refl true
theorem clean01_pe_chk_332 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31334 75 = true := Eq.refl true
theorem clean01_pe_chk_336 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31678 98 = true := Eq.refl true
theorem clean01_pe_chk_340 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 31999 96 = true := Eq.refl true
theorem clean01_pe_chk_344 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 32421 81 = true := Eq.refl true
theorem clean01_pe_chk_348 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 32819 76 = true := Eq.refl true
theorem clean01_pe_chk_352 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33152 98 = true := Eq.refl true
theorem clean01_pe_chk_356 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33483 93 = true := Eq.refl true
theorem clean01_pe_chk_360 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 33895 82 = true := Eq.refl true
theorem clean01_pe_chk_364 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34236 89 = true := Eq.refl true
theorem clean01_pe_chk_368 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34599 117 = true := Eq.refl true
theorem clean01_pe_chk_372 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 34996 96 = true := Eq.refl true
theorem clean01_pe_chk_376 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35371 71 = true := Eq.refl true
theorem clean01_pe_chk_380 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 35728 76 = true := Eq.refl true
theorem clean01_pe_chk_384 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36008 86 = true := Eq.refl true
theorem clean01_pe_chk_388 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36418 69 = true := Eq.refl true
theorem clean01_pe_chk_392 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36717 70 = true := Eq.refl true
theorem clean01_pe_chk_396 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 36960 54 = true := Eq.refl true
theorem clean01_pe_chk_400 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 37396 162 = true := Eq.refl true
theorem clean01_pe_chk_404 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 37996 93 = true := Eq.refl true
theorem clean01_pe_chk_408 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 38307 83 = true := Eq.refl true
theorem clean01_pe_chk_412 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 38745 91 = true := Eq.refl true
theorem clean01_pe_chk_416 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 39162 95 = true := Eq.refl true
theorem clean01_pe_chk_420 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 39517 99 = true := Eq.refl true
theorem clean01_pe_chk_424 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 39931 77 = true := Eq.refl true
theorem clean01_pe_chk_428 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 40259 104 = true := Eq.refl true
theorem clean01_pe_chk_432 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 40733 118 = true := Eq.refl true
theorem clean01_pe_chk_436 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 41188 127 = true := Eq.refl true
theorem clean01_pe_chk_440 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 41627 89 = true := Eq.refl true
theorem clean01_pe_chk_444 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42013 122 = true := Eq.refl true
theorem clean01_pe_chk_448 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42365 70 = true := Eq.refl true
theorem clean01_pe_chk_452 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 42742 98 = true := Eq.refl true
theorem clean01_pe_chk_456 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43119 89 = true := Eq.refl true
theorem clean01_pe_chk_460 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43489 67 = true := Eq.refl true
theorem clean01_pe_chk_464 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 43853 91 = true := Eq.refl true
theorem clean01_pe_chk_468 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44207 107 = true := Eq.refl true
theorem clean01_pe_chk_472 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44579 79 = true := Eq.refl true
theorem clean01_pe_chk_476 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 44897 97 = true := Eq.refl true
theorem clean01_pe_chk_480 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 45227 92 = true := Eq.refl true
theorem clean01_pe_chk_484 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 45618 118 = true := Eq.refl true
theorem clean01_pe_chk_488 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 46121 101 = true := Eq.refl true
theorem clean01_pe_chk_492 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 46533 102 = true := Eq.refl true
theorem clean01_pe_chk_496 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 47113 68 = true := Eq.refl true
theorem clean01_pe_chk_500 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 47427 74 = true := Eq.refl true
theorem clean01_pe_chk_504 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 47859 135 = true := Eq.refl true
theorem clean01_pe_chk_508 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 48569 202 = true := Eq.refl true
theorem clean01_pe_chk_512 : checkRangeFast (checkPEdgeByVStepAt clean01_Mv clean01_pools clean01_vStep clean01_peByP1) 49402 330 = true := Eq.refl true
theorem clean01_node_chk_0 : checkRangeFast (clean01_checkNodeAll) 0 432 = true := Eq.refl true
theorem clean01_node_chk_4 : checkRangeFast (clean01_checkNodeAll) 1741 437 = true := Eq.refl true
theorem clean01_node_chk_8 : checkRangeFast (clean01_checkNodeAll) 3482 439 = true := Eq.refl true
theorem clean01_node_chk_12 : checkRangeFast (clean01_checkNodeAll) 5340 436 = true := Eq.refl true
theorem clean01_node_chk_16 : checkRangeFast (clean01_checkNodeAll) 7480 1215 = true := Eq.refl true
theorem clean01_node_chk_20 : checkRangeFast (clean01_checkNodeAll) 10099 476 = true := Eq.refl true
theorem clean01_node_chk_24 : checkRangeFast (clean01_checkNodeAll) 13476 438 = true := Eq.refl true
theorem clean01_node_chk_28 : checkRangeFast (clean01_checkNodeAll) 15313 1918 = true := Eq.refl true
theorem clean01_node_chk_32 : checkRangeFast (clean01_checkNodeAll) 18530 438 = true := Eq.refl true
theorem clean01_node_chk_36 : checkRangeFast (clean01_checkNodeAll) 22511 824 = true := Eq.refl true
theorem clean01_node_chk_40 : checkRangeFast (clean01_checkNodeAll) 25987 567 = true := Eq.refl true
theorem clean01_node_chk_44 : checkRangeFast (clean01_checkNodeAll) 30005 521 = true := Eq.refl true
theorem clean01_node_chk_48 : checkRangeFast (clean01_checkNodeAll) 33836 840 = true := Eq.refl true
theorem clean01_node_chk_52 : checkRangeFast (clean01_checkNodeAll) 37470 1356 = true := Eq.refl true
theorem clean01_node_chk_56 : checkRangeFast (clean01_checkNodeAll) 41094 2121 = true := Eq.refl true
theorem clean01_node_chk_60 : checkRangeFast (clean01_checkNodeAll) 45431 2049 = true := Eq.refl true
theorem clean01_node_chk_64 : checkRangeFast (clean01_checkNodeAll) 49690 2050 = true := Eq.refl true
theorem clean01_node_chk_68 : checkRangeFast (clean01_checkNodeAll) 53954 2043 = true := Eq.refl true
theorem clean01_node_chk_72 : checkRangeFast (clean01_checkNodeAll) 58216 2049 = true := Eq.refl true
theorem clean01_node_chk_76 : checkRangeFast (clean01_checkNodeAll) 62477 2053 = true := Eq.refl true
theorem clean01_node_chk_80 : checkRangeFast (clean01_checkNodeAll) 66730 2054 = true := Eq.refl true
theorem clean01_node_chk_84 : checkRangeFast (clean01_checkNodeAll) 70991 2056 = true := Eq.refl true
theorem clean01_node_chk_88 : checkRangeFast (clean01_checkNodeAll) 75255 2054 = true := Eq.refl true
theorem clean01_node_chk_92 : checkRangeFast (clean01_checkNodeAll) 79518 2050 = true := Eq.refl true
theorem clean01_node_chk_96 : checkRangeFast (clean01_checkNodeAll) 83778 2042 = true := Eq.refl true
theorem clean01_node_chk_100 : checkRangeFast (clean01_checkNodeAll) 88041 2041 = true := Eq.refl true
theorem clean01_node_chk_104 : checkRangeFast (clean01_checkNodeAll) 92306 1957 = true := Eq.refl true
theorem clean01_node_chk_108 : checkRangeFast (clean01_checkNodeAll) 96196 2062 = true := Eq.refl true
theorem clean01_node_chk_112 : checkRangeFast (clean01_checkNodeAll) 100678 1778 = true := Eq.refl true
theorem clean01_node_chk_116 : checkRangeFast (clean01_checkNodeAll) 104112 491 = true := Eq.refl true
theorem clean01_node_chk_120 : checkRangeFast (clean01_checkNodeAll) 108013 707 = true := Eq.refl true
theorem clean01_node_chk_124 : checkRangeFast (clean01_checkNodeAll) 112161 694 = true := Eq.refl true
theorem clean01_node_chk_128 : checkRangeFast (clean01_checkNodeAll) 116624 710 = true := Eq.refl true
theorem clean01_node_chk_132 : checkRangeFast (clean01_checkNodeAll) 121004 826 = true := Eq.refl true
theorem clean01_node_chk_136 : checkRangeFast (clean01_checkNodeAll) 124998 706 = true := Eq.refl true
theorem clean01_node_chk_140 : checkRangeFast (clean01_checkNodeAll) 128933 810 = true := Eq.refl true
theorem clean01_node_chk_144 : checkRangeFast (clean01_checkNodeAll) 133141 670 = true := Eq.refl true
theorem clean01_node_chk_148 : checkRangeFast (clean01_checkNodeAll) 137308 658 = true := Eq.refl true
theorem clean01_node_chk_152 : checkRangeFast (clean01_checkNodeAll) 141741 841 = true := Eq.refl true
theorem clean01_node_chk_156 : checkRangeFast (clean01_checkNodeAll) 146342 820 = true := Eq.refl true
theorem clean01_node_chk_160 : checkRangeFast (clean01_checkNodeAll) 150871 820 = true := Eq.refl true
theorem clean01_node_chk_164 : checkRangeFast (clean01_checkNodeAll) 155455 822 = true := Eq.refl true
theorem clean01_node_chk_168 : checkRangeFast (clean01_checkNodeAll) 160041 821 = true := Eq.refl true
theorem clean01_node_chk_172 : checkRangeFast (clean01_checkNodeAll) 164396 1315 = true := Eq.refl true
theorem clean01_node_chk_176 : checkRangeFast (clean01_checkNodeAll) 169976 1874 = true := Eq.refl true
theorem clean01_node_chk_180 : checkRangeFast (clean01_checkNodeAll) 175640 579 = true := Eq.refl true
theorem clean01_node_chk_184 : checkRangeFast (clean01_checkNodeAll) 179852 939 = true := Eq.refl true
theorem clean01_node_chk_188 : checkRangeFast (clean01_checkNodeAll) 184848 1025 = true := Eq.refl true
theorem clean01_node_chk_192 : checkRangeFast (clean01_checkNodeAll) 190146 1435 = true := Eq.refl true
theorem clean01_node_chk_196 : checkRangeFast (clean01_checkNodeAll) 195830 1852 = true := Eq.refl true
theorem clean01_node_chk_200 : checkRangeFast (clean01_checkNodeAll) 201970 1023 = true := Eq.refl true
theorem clean01_node_chk_204 : checkRangeFast (clean01_checkNodeAll) 207199 1488 = true := Eq.refl true
theorem clean01_node_chk_208 : checkRangeFast (clean01_checkNodeAll) 214248 1360 = true := Eq.refl true
theorem clean01_node_chk_212 : checkRangeFast (clean01_checkNodeAll) 221108 2130 = true := Eq.refl true
theorem clean01_node_chk_216 : checkRangeFast (clean01_checkNodeAll) 227338 472 = true := Eq.refl true
theorem clean01_node_chk_220 : checkRangeFast (clean01_checkNodeAll) 230801 1360 = true := Eq.refl true
theorem clean01_node_chk_224 : checkRangeFast (clean01_checkNodeAll) 236433 1027 = true := Eq.refl true
theorem clean01_node_chk_228 : checkRangeFast (clean01_checkNodeAll) 241076 1178 = true := Eq.refl true
theorem clean01_node_chk_232 : checkRangeFast (clean01_checkNodeAll) 248407 659 = true := Eq.refl true
theorem clean01_node_chk_236 : checkRangeFast (clean01_checkNodeAll) 252956 852 = true := Eq.refl true
theorem clean01_node_chk_240 : checkRangeFast (clean01_checkNodeAll) 257891 1206 = true := Eq.refl true
theorem clean01_node_chk_244 : checkRangeFast (clean01_checkNodeAll) 262814 957 = true := Eq.refl true
theorem clean01_node_chk_248 : checkRangeFast (clean01_checkNodeAll) 266864 1441 = true := Eq.refl true
theorem clean01_node_chk_252 : checkRangeFast (clean01_checkNodeAll) 273743 752 = true := Eq.refl true
theorem clean01_node_chk_256 : checkRangeFast (clean01_checkNodeAll) 281234 2028 = true := Eq.refl true
theorem clean01_node_chk_260 : checkRangeFast (clean01_checkNodeAll) 287368 2898 = true := Eq.refl true
theorem clean01_node_chk_264 : checkRangeFast (clean01_checkNodeAll) 296184 2012 = true := Eq.refl true
theorem clean01_node_chk_268 : checkRangeFast (clean01_checkNodeAll) 304635 1856 = true := Eq.refl true
theorem clean01_node_chk_272 : checkRangeFast (clean01_checkNodeAll) 313172 1941 = true := Eq.refl true
theorem clean01_node_chk_276 : checkRangeFast (clean01_checkNodeAll) 321789 1981 = true := Eq.refl true
theorem clean01_node_chk_280 : checkRangeFast (clean01_checkNodeAll) 327263 2493 = true := Eq.refl true
theorem clean01_node_chk_284 : checkRangeFast (clean01_checkNodeAll) 334053 669 = true := Eq.refl true
theorem clean01_node_chk_288 : checkRangeFast (clean01_checkNodeAll) 339743 2841 = true := Eq.refl true
theorem clean01_node_chk_292 : checkRangeFast (clean01_checkNodeAll) 348332 2818 = true := Eq.refl true
theorem clean01_node_chk_296 : checkRangeFast (clean01_checkNodeAll) 356321 850 = true := Eq.refl true
theorem clean01_node_chk_300 : checkRangeFast (clean01_checkNodeAll) 364424 2954 = true := Eq.refl true
theorem clean01_node_chk_304 : checkRangeFast (clean01_checkNodeAll) 374985 2316 = true := Eq.refl true
theorem clean01_node_chk_308 : checkRangeFast (clean01_checkNodeAll) 385459 2499 = true := Eq.refl true
theorem clean01_node_chk_312 : checkRangeFast (clean01_checkNodeAll) 395685 2700 = true := Eq.refl true
theorem clean01_node_chk_316 : checkRangeFast (clean01_checkNodeAll) 406450 2306 = true := Eq.refl true
theorem clean01_node_chk_320 : checkRangeFast (clean01_checkNodeAll) 416483 2993 = true := Eq.refl true
theorem clean01_node_chk_324 : checkRangeFast (clean01_checkNodeAll) 427204 2367 = true := Eq.refl true
theorem clean01_node_chk_328 : checkRangeFast (clean01_checkNodeAll) 437302 2993 = true := Eq.refl true
theorem clean01_node_chk_332 : checkRangeFast (clean01_checkNodeAll) 448069 2411 = true := Eq.refl true
theorem clean01_node_chk_336 : checkRangeFast (clean01_checkNodeAll) 458457 2830 = true := Eq.refl true
theorem clean01_node_chk_340 : checkRangeFast (clean01_checkNodeAll) 468942 2455 = true := Eq.refl true
theorem clean01_node_chk_344 : checkRangeFast (clean01_checkNodeAll) 479585 2613 = true := Eq.refl true
theorem clean01_node_chk_348 : checkRangeFast (clean01_checkNodeAll) 490472 2451 = true := Eq.refl true
theorem clean01_node_chk_352 : checkRangeFast (clean01_checkNodeAll) 501302 2838 = true := Eq.refl true
theorem clean01_node_chk_356 : checkRangeFast (clean01_checkNodeAll) 512212 2674 = true := Eq.refl true
theorem clean01_node_chk_360 : checkRangeFast (clean01_checkNodeAll) 523226 2992 = true := Eq.refl true
theorem clean01_node_chk_364 : checkRangeFast (clean01_checkNodeAll) 534497 2674 = true := Eq.refl true
theorem clean01_node_chk_368 : checkRangeFast (clean01_checkNodeAll) 545511 2736 = true := Eq.refl true
theorem clean01_node_chk_372 : checkRangeFast (clean01_checkNodeAll) 556715 2922 = true := Eq.refl true
theorem clean01_node_chk_376 : checkRangeFast (clean01_checkNodeAll) 568355 2863 = true := Eq.refl true
theorem clean01_node_chk_380 : checkRangeFast (clean01_checkNodeAll) 579988 2862 = true := Eq.refl true
theorem clean01_node_chk_384 : checkRangeFast (clean01_checkNodeAll) 591565 2991 = true := Eq.refl true
theorem clean01_node_chk_388 : checkRangeFast (clean01_checkNodeAll) 603371 2801 = true := Eq.refl true
theorem clean01_node_chk_392 : checkRangeFast (clean01_checkNodeAll) 614987 2912 = true := Eq.refl true
theorem clean01_vext_chk_0 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 0 92 = true := Eq.refl true
theorem clean01_vext_chk_4 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 223 50 = true := Eq.refl true
theorem clean01_vext_chk_8 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 513 111 = true := Eq.refl true
theorem clean01_vext_chk_12 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 1166 106 = true := Eq.refl true
theorem clean01_vext_chk_16 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 1579 151 = true := Eq.refl true
theorem clean01_vext_chk_20 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 2144 90 = true := Eq.refl true
theorem clean01_vext_chk_24 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 2474 91 = true := Eq.refl true
theorem clean01_vext_chk_28 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 2970 133 = true := Eq.refl true
theorem clean01_vext_chk_32 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 3493 109 = true := Eq.refl true
theorem clean01_vext_chk_36 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 3877 93 = true := Eq.refl true
theorem clean01_vext_chk_40 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 4469 329 = true := Eq.refl true
theorem clean01_vext_chk_44 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 5440 224 = true := Eq.refl true
theorem clean01_vext_chk_48 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 6262 222 = true := Eq.refl true
theorem clean01_vext_chk_52 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 7122 224 = true := Eq.refl true
theorem clean01_vext_chk_56 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 7993 222 = true := Eq.refl true
theorem clean01_vext_chk_60 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 8854 192 = true := Eq.refl true
theorem clean01_vext_chk_64 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 9645 211 = true := Eq.refl true
theorem clean01_vext_chk_68 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 10448 316 = true := Eq.refl true
theorem clean01_vext_chk_72 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 11401 175 = true := Eq.refl true
theorem clean01_vext_chk_76 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 12628 673 = true := Eq.refl true
theorem clean01_vext_chk_80 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 13768 75 = true := Eq.refl true
theorem clean01_vext_chk_84 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 14185 256 = true := Eq.refl true
theorem clean01_vext_chk_88 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 14973 241 = true := Eq.refl true
theorem clean01_vext_chk_92 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 15603 201 = true := Eq.refl true
theorem clean01_vext_chk_96 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 16260 118 = true := Eq.refl true
theorem clean01_vext_chk_100 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 16699 178 = true := Eq.refl true
theorem clean01_vext_chk_104 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 17574 282 = true := Eq.refl true
theorem clean01_vext_chk_108 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 18347 240 = true := Eq.refl true
theorem clean01_vext_chk_112 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 19126 147 = true := Eq.refl true
theorem clean01_vext_chk_116 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 19716 133 = true := Eq.refl true
theorem clean01_vext_chk_120 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 20551 309 = true := Eq.refl true
theorem clean01_vext_chk_124 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 21401 213 = true := Eq.refl true
theorem clean01_vext_chk_128 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 22263 194 = true := Eq.refl true
theorem clean01_vext_chk_132 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 22941 198 = true := Eq.refl true
theorem clean01_vext_chk_136 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 23696 203 = true := Eq.refl true
theorem clean01_vext_chk_140 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 24488 522 = true := Eq.refl true
theorem clean01_vext_chk_144 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 26248 123 = true := Eq.refl true
theorem clean01_vext_chk_148 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 26827 177 = true := Eq.refl true
theorem clean01_vext_chk_152 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 27815 197 = true := Eq.refl true
theorem clean01_vext_chk_156 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 28467 177 = true := Eq.refl true
theorem clean01_vext_chk_160 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 29332 264 = true := Eq.refl true
theorem clean01_vext_chk_164 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 30194 189 = true := Eq.refl true
theorem clean01_vext_chk_168 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 31062 178 = true := Eq.refl true
theorem clean01_vext_chk_172 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 32100 185 = true := Eq.refl true
theorem clean01_vext_chk_176 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 32912 142 = true := Eq.refl true
theorem clean01_vext_chk_180 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 33539 260 = true := Eq.refl true
theorem clean01_vext_chk_184 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 34524 194 = true := Eq.refl true
theorem clean01_vext_chk_188 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 35528 340 = true := Eq.refl true
theorem clean01_vext_chk_192 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 36828 226 = true := Eq.refl true
theorem clean01_vext_chk_196 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 37712 197 = true := Eq.refl true
theorem clean01_vext_chk_200 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 38425 166 = true := Eq.refl true
theorem clean01_vext_chk_204 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 39442 240 = true := Eq.refl true
theorem clean01_vext_chk_208 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 40461 182 = true := Eq.refl true
theorem clean01_vext_chk_212 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 41160 273 = true := Eq.refl true
theorem clean01_vext_chk_216 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 42262 318 = true := Eq.refl true
theorem clean01_vext_chk_220 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 43037 143 = true := Eq.refl true
theorem clean01_vext_chk_224 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 43852 366 = true := Eq.refl true
theorem clean01_vext_chk_228 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 44816 334 = true := Eq.refl true
theorem clean01_vext_chk_232 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 45631 161 = true := Eq.refl true
theorem clean01_vext_chk_236 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 46198 118 = true := Eq.refl true
theorem clean01_vext_chk_240 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 46624 101 = true := Eq.refl true
theorem clean01_vext_chk_244 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 47332 190 = true := Eq.refl true
theorem clean01_vext_chk_248 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 48237 314 = true := Eq.refl true
theorem clean01_vext_chk_252 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 49398 255 = true := Eq.refl true
theorem clean01_vext_chk_256 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 50562 201 = true := Eq.refl true
theorem clean01_vext_chk_260 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 51397 184 = true := Eq.refl true
theorem clean01_vext_chk_264 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 52029 243 = true := Eq.refl true
theorem clean01_vext_chk_268 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 53126 345 = true := Eq.refl true
theorem clean01_vext_chk_272 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 54496 394 = true := Eq.refl true
theorem clean01_vext_chk_276 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 55684 265 = true := Eq.refl true
theorem clean01_vext_chk_280 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 56607 298 = true := Eq.refl true
theorem clean01_vext_chk_284 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 57913 245 = true := Eq.refl true
theorem clean01_vext_chk_288 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 58927 388 = true := Eq.refl true
theorem clean01_vext_chk_292 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 60564 354 = true := Eq.refl true
theorem clean01_vext_chk_296 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 61746 203 = true := Eq.refl true
theorem clean01_vext_chk_300 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 62754 210 = true := Eq.refl true
theorem clean01_vext_chk_304 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 63856 227 = true := Eq.refl true
theorem clean01_vext_chk_308 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 64730 297 = true := Eq.refl true
theorem clean01_vext_chk_312 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 65882 270 = true := Eq.refl true
theorem clean01_vext_chk_316 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 67266 262 = true := Eq.refl true
theorem clean01_vext_chk_320 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 68156 322 = true := Eq.refl true
theorem clean01_vext_chk_324 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 69362 310 = true := Eq.refl true
theorem clean01_vext_chk_328 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 70489 209 = true := Eq.refl true
theorem clean01_vext_chk_332 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 71649 490 = true := Eq.refl true
theorem clean01_vext_chk_336 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 72840 459 = true := Eq.refl true
theorem clean01_vext_chk_340 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 74395 522 = true := Eq.refl true
theorem clean01_vext_chk_344 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 75889 438 = true := Eq.refl true
theorem clean01_vext_chk_348 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 77316 430 = true := Eq.refl true
theorem clean01_vext_chk_352 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 79058 454 = true := Eq.refl true
theorem clean01_vext_chk_356 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 80885 535 = true := Eq.refl true
theorem clean01_vext_chk_360 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 82614 279 = true := Eq.refl true
theorem clean01_vext_chk_364 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 84077 442 = true := Eq.refl true
theorem clean01_vext_chk_368 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 86020 278 = true := Eq.refl true
theorem clean01_vext_chk_372 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 87785 641 = true := Eq.refl true
theorem clean01_vext_chk_376 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 89663 544 = true := Eq.refl true
theorem clean01_vext_chk_380 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 91584 407 = true := Eq.refl true
theorem clean01_vext_chk_384 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 93130 416 = true := Eq.refl true
theorem clean01_vext_chk_388 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 94836 379 = true := Eq.refl true
theorem clean01_vext_chk_392 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 96103 632 = true := Eq.refl true
theorem clean01_vext_chk_396 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 98328 487 = true := Eq.refl true
theorem clean01_vext_chk_400 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 100388 253 = true := Eq.refl true
theorem clean01_vext_chk_404 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 101839 310 = true := Eq.refl true
theorem clean01_vext_chk_408 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 103582 260 = true := Eq.refl true
theorem clean01_vext_chk_412 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 105049 551 = true := Eq.refl true
theorem clean01_vext_chk_416 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 107600 594 = true := Eq.refl true
theorem clean01_vext_chk_420 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 109313 758 = true := Eq.refl true
theorem clean01_vext_chk_424 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 111460 271 = true := Eq.refl true
theorem clean01_vext_chk_428 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 112695 155 = true := Eq.refl true
theorem clean01_vext_chk_432 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 113708 270 = true := Eq.refl true
theorem clean01_vext_chk_436 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 115075 825 = true := Eq.refl true
theorem clean01_vext_chk_440 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 118311 938 = true := Eq.refl true
theorem clean01_vext_chk_444 : checkRangeFast (checkVExtAt clean01_Ns 80 clean01_vecs clean01_extTbl clean01_outPoolsI clean01_vExt) 120548 387 = true := Eq.refl true
theorem clean01_init_chk_0 : checkRangeFast (clean01_checkInitOne) 0 10 = true := Eq.refl true
theorem clean01_init_chk_4 : checkRangeFast (clean01_checkInitOne) 40 10 = true := Eq.refl true
theorem clean01_init_chk_8 : checkRangeFast (clean01_checkInitOne) 80 10 = true := Eq.refl true
theorem clean01_init_chk_12 : checkRangeFast (clean01_checkInitOne) 120 10 = true := Eq.refl true
theorem clean01_init_chk_16 : checkRangeFast (clean01_checkInitOne) 160 10 = true := Eq.refl true
theorem clean01_init_chk_20 : checkRangeFast (clean01_checkInitOne) 200 10 = true := Eq.refl true
theorem clean01_init_chk_24 : checkRangeFast (clean01_checkInitOne) 238 9 = true := Eq.refl true
theorem clean01_edge_chk_0 : checkRangeFast (clean01_checkEdgeOne) 0 80 = true := Eq.refl true
private theorem clean01_edge_chk_4_a : checkRangeFast (clean01_checkEdgeOne) 320 20 = true := Eq.refl true
private theorem clean01_edge_chk_4_b : checkRangeFast (clean01_checkEdgeOne) 340 20 = true := Eq.refl true
private theorem clean01_edge_chk_4_c1 : checkRangeFast (clean01_checkEdgeOne) 360 5 = true := Eq.refl true
private theorem clean01_edge_chk_4_c2 : checkRangeFast (clean01_checkEdgeOne) 365 5 = true := Eq.refl true
private theorem clean01_edge_chk_4_c3 : checkRangeFast (clean01_checkEdgeOne) 370 5 = true := Eq.refl true
private theorem clean01_edge_chk_4_c4 : checkRangeFast (clean01_checkEdgeOne) 375 5 = true := Eq.refl true
private theorem clean01_edge_chk_4_c : checkRangeFast (clean01_checkEdgeOne) 360 20 = true :=
  checkRangeFast_quad clean01_edge_chk_4_c1 clean01_edge_chk_4_c2 clean01_edge_chk_4_c3 clean01_edge_chk_4_c4 rfl rfl rfl rfl
private theorem clean01_edge_chk_4_d : checkRangeFast (clean01_checkEdgeOne) 380 20 = true := Eq.refl true
theorem clean01_edge_chk_4 : checkRangeFast (clean01_checkEdgeOne) 320 80 = true :=
  checkRangeFast_quad clean01_edge_chk_4_a clean01_edge_chk_4_b clean01_edge_chk_4_c clean01_edge_chk_4_d rfl rfl rfl rfl
theorem clean01_edge_chk_8 : checkRangeFast (clean01_checkEdgeOne) 640 80 = true := Eq.refl true
theorem clean01_edge_chk_12 : checkRangeFast (clean01_checkEdgeOne) 960 80 = true := Eq.refl true
theorem clean01_edge_chk_16 : checkRangeFast (clean01_checkEdgeOne) 1280 80 = true := Eq.refl true
theorem clean01_edge_chk_20 : checkRangeFast (clean01_checkEdgeOne) 1600 80 = true := Eq.refl true
theorem clean01_edge_chk_24 : checkRangeFast (clean01_checkEdgeOne) 1920 80 = true := Eq.refl true
theorem clean01_edge_chk_28 : checkRangeFast (clean01_checkEdgeOne) 2240 80 = true := Eq.refl true
theorem clean01_edge_chk_32 : checkRangeFast (clean01_checkEdgeOne) 2559 79 = true := Eq.refl true
theorem clean01_edge_chk_36 : checkRangeFast (clean01_checkEdgeOne) 2875 79 = true := Eq.refl true
theorem clean01_edge_chk_40 : checkRangeFast (clean01_checkEdgeOne) 3191 79 = true := Eq.refl true
theorem clean01_edge_chk_44 : checkRangeFast (clean01_checkEdgeOne) 3507 79 = true := Eq.refl true
private theorem clean01_edge_chk_48_a : checkRangeFast (clean01_checkEdgeOne) 3823 20 = true := Eq.refl true
private theorem clean01_edge_chk_48_b : checkRangeFast (clean01_checkEdgeOne) 3843 20 = true := Eq.refl true
private theorem clean01_edge_chk_48_c : checkRangeFast (clean01_checkEdgeOne) 3863 20 = true := Eq.refl true
private theorem clean01_edge_chk_48_d : checkRangeFast (clean01_checkEdgeOne) 3883 19 = true := Eq.refl true
theorem clean01_edge_chk_48 : checkRangeFast (clean01_checkEdgeOne) 3823 79 = true :=
  checkRangeFast_quad clean01_edge_chk_48_a clean01_edge_chk_48_b clean01_edge_chk_48_c clean01_edge_chk_48_d rfl rfl rfl rfl
theorem clean01_edge_chk_52 : checkRangeFast (clean01_checkEdgeOne) 4139 79 = true := Eq.refl true
theorem clean01_edge_chk_56 : checkRangeFast (clean01_checkEdgeOne) 4455 79 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleClean01
