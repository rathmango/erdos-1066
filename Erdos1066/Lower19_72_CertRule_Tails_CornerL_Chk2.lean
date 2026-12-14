module

public import Erdos1066.Lower19_72_CertRule_Tails_CornerL_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleNat
set_option maxRecDepth 200000

theorem cornerL_chk_2 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 366 54 = true := Eq.refl true
theorem cornerL_chk_6 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 548 38 = true := Eq.refl true
theorem cornerL_chk_10 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 675 28 = true := Eq.refl true
theorem cornerL_chk_14 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 773 32 = true := Eq.refl true
theorem cornerL_chk_18 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 859 21 = true := Eq.refl true
theorem cornerL_chk_22 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 941 15 = true := Eq.refl true
theorem cornerL_meta_chk_2 : checkRangeAll cornerL_checkNodeMeta 80 40 = true := Eq.refl true
theorem cornerL_meta_chk_6 : checkRangeAll cornerL_checkNodeMeta 240 40 = true := Eq.refl true
theorem cornerL_meta_chk_10 : checkRangeAll cornerL_checkNodeMeta 400 40 = true := Eq.refl true
theorem cornerL_meta_chk_14 : checkRangeAll cornerL_checkNodeMeta 560 40 = true := Eq.refl true
theorem cornerL_meta_chk_18 : checkRangeAll cornerL_checkNodeMeta 720 40 = true := Eq.refl true
theorem cornerL_meta_chk_22 : checkRangeAll cornerL_checkNodeMeta 880 40 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleTails
