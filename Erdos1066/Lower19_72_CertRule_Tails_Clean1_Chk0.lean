module

public import Erdos1066.Lower19_72_CertRule_Tails_Clean1_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleTails

open Erdos1066.Lower19_72.CertRuleNat

set_option maxRecDepth 200000

theorem clean1_inv_ok : checkT16Inv clean1_N 720000 clean1_codeOf clean1_ctrlTree 0 1 = true := Eq.refl true
theorem clean1_chk_0 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 0 357 = true := Eq.refl true
theorem clean1_chk_4 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 938 131 = true := Eq.refl true
theorem clean1_chk_8 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 1346 50 = true := Eq.refl true
theorem clean1_chk_12 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 1601 68 = true := Eq.refl true
theorem clean1_chk_16 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 1819 42 = true := Eq.refl true
theorem clean1_chk_20 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 2001 36 = true := Eq.refl true
theorem clean1_chk_24 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 2133 54 = true := Eq.refl true
theorem clean1_chk_28 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 2277 39 = true := Eq.refl true
theorem clean1_chk_32 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 2438 8 = true := Eq.refl true
theorem clean1_chk_36 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 2559 31 = true := Eq.refl true
theorem clean1_chk_40 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 2651 37 = true := Eq.refl true
theorem clean1_chk_44 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 2780 24 = true := Eq.refl true
theorem clean1_chk_48 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 2853 41 = true := Eq.refl true
theorem clean1_chk_52 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 2987 28 = true := Eq.refl true
theorem clean1_chk_56 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3053 26 = true := Eq.refl true
theorem clean1_chk_60 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3145 40 = true := Eq.refl true
theorem clean1_chk_64 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3244 6 = true := Eq.refl true
theorem clean1_chk_68 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3316 18 = true := Eq.refl true
theorem clean1_chk_72 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3413 23 = true := Eq.refl true
theorem clean1_chk_76 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3456 34 = true := Eq.refl true
theorem clean1_chk_80 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3550 35 = true := Eq.refl true
theorem clean1_chk_84 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3644 5 = true := Eq.refl true
theorem clean1_chk_88 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3702 17 = true := Eq.refl true
theorem clean1_chk_92 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3786 15 = true := Eq.refl true
theorem clean1_chk_96 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3847 5 = true := Eq.refl true
theorem clean1_chk_100 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3901 19 = true := Eq.refl true
theorem clean1_chk_104 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 3984 13 = true := Eq.refl true
theorem clean1_chk_108 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 4048 5 = true := Eq.refl true
theorem clean1_chk_112 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 4101 15 = true := Eq.refl true
theorem clean1_chk_116 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 4174 19 = true := Eq.refl true
theorem clean1_chk_120 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 4206 15 = true := Eq.refl true
theorem clean1_chk_124 : checkAdjChunk clean1_N clean1_vecs clean1_nodes clean1_adj clean1_wits 4256 10 = true := Eq.refl true
theorem clean1_meta_chk_0 : checkRangeAll clean1_checkNodeMeta 0 70 = true := Eq.refl true
theorem clean1_meta_chk_4 : checkRangeAll clean1_checkNodeMeta 280 70 = true := Eq.refl true
theorem clean1_meta_chk_8 : checkRangeAll clean1_checkNodeMeta 560 70 = true := Eq.refl true
theorem clean1_meta_chk_12 : checkRangeAll clean1_checkNodeMeta 840 70 = true := Eq.refl true
theorem clean1_meta_chk_16 : checkRangeAll clean1_checkNodeMeta 1120 70 = true := Eq.refl true
theorem clean1_meta_chk_20 : checkRangeAll clean1_checkNodeMeta 1400 70 = true := Eq.refl true
theorem clean1_meta_chk_24 : checkRangeAll clean1_checkNodeMeta 1680 70 = true := Eq.refl true
theorem clean1_meta_chk_28 : checkRangeAll clean1_checkNodeMeta 1960 70 = true := Eq.refl true
theorem clean1_meta_chk_32 : checkRangeAll clean1_checkNodeMeta 2240 70 = true := Eq.refl true
theorem clean1_meta_chk_36 : checkRangeAll clean1_checkNodeMeta 2520 70 = true := Eq.refl true
theorem clean1_meta_chk_40 : checkRangeAll clean1_checkNodeMeta 2800 70 = true := Eq.refl true
theorem clean1_meta_chk_44 : checkRangeAll clean1_checkNodeMeta 3080 70 = true := Eq.refl true
theorem clean1_meta_chk_48 : checkRangeAll clean1_checkNodeMeta 3360 70 = true := Eq.refl true
theorem clean1_meta_chk_52 : checkRangeAll clean1_checkNodeMeta 3640 70 = true := Eq.refl true
theorem clean1_meta_chk_56 : checkRangeAll clean1_checkNodeMeta 3920 70 = true := Eq.refl true
theorem clean1_meta_chk_60 : checkRangeAll clean1_checkNodeMeta 4200 70 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleTails
