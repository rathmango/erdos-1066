module

public import Erdos1066.Lower19_72_CertRule_Tails_CornerL_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleNat
set_option maxRecDepth 200000

theorem cornerL_chk_0 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 0 277 = true := Eq.refl true
theorem cornerL_chk_4 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 467 41 = true := Eq.refl true
theorem cornerL_chk_8 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 620 22 = true := Eq.refl true
theorem cornerL_chk_12 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 727 32 = true := Eq.refl true
theorem cornerL_chk_16 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 817 32 = true := Eq.refl true
theorem cornerL_chk_20 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 900 19 = true := Eq.refl true
theorem cornerL_meta_chk_0 : checkRangeAll cornerL_checkNodeMeta 0 40 = true := Eq.refl true
theorem cornerL_meta_chk_4 : checkRangeAll cornerL_checkNodeMeta 160 40 = true := Eq.refl true
theorem cornerL_meta_chk_8 : checkRangeAll cornerL_checkNodeMeta 320 40 = true := Eq.refl true
theorem cornerL_meta_chk_12 : checkRangeAll cornerL_checkNodeMeta 480 40 = true := Eq.refl true
theorem cornerL_meta_chk_16 : checkRangeAll cornerL_checkNodeMeta 640 40 = true := Eq.refl true
theorem cornerL_meta_chk_20 : checkRangeAll cornerL_checkNodeMeta 800 40 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleTails
