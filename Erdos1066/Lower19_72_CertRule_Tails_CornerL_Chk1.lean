module

public import Erdos1066.Lower19_72_CertRule_Tails_CornerL_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleNat
set_option maxRecDepth 200000

theorem cornerL_chk_1 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 277 89 = true := Eq.refl true
theorem cornerL_chk_5 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 508 40 = true := Eq.refl true
theorem cornerL_chk_9 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 642 33 = true := Eq.refl true
theorem cornerL_chk_13 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 759 14 = true := Eq.refl true
theorem cornerL_chk_17 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 849 10 = true := Eq.refl true
theorem cornerL_chk_21 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 919 22 = true := Eq.refl true
theorem cornerL_meta_chk_1 : checkRangeAll cornerL_checkNodeMeta 40 40 = true := Eq.refl true
theorem cornerL_meta_chk_5 : checkRangeAll cornerL_checkNodeMeta 200 40 = true := Eq.refl true
theorem cornerL_meta_chk_9 : checkRangeAll cornerL_checkNodeMeta 360 40 = true := Eq.refl true
theorem cornerL_meta_chk_13 : checkRangeAll cornerL_checkNodeMeta 520 40 = true := Eq.refl true
theorem cornerL_meta_chk_17 : checkRangeAll cornerL_checkNodeMeta 680 40 = true := Eq.refl true
theorem cornerL_meta_chk_21 : checkRangeAll cornerL_checkNodeMeta 840 40 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleTails
