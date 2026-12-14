module

public import Erdos1066.Lower19_72_CertRule_Tails_CornerL_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleNat
set_option maxRecDepth 200000

theorem cornerL_chk_3 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 420 47 = true := Eq.refl true
theorem cornerL_chk_7 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 586 34 = true := Eq.refl true
theorem cornerL_chk_11 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 703 24 = true := Eq.refl true
theorem cornerL_chk_15 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 805 12 = true := Eq.refl true
theorem cornerL_chk_19 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 880 20 = true := Eq.refl true
theorem cornerL_chk_23 : checkAdjChunk cornerL_N cornerL_vecs cornerL_nodes cornerL_adj cornerL_wits 956 2 = true := Eq.refl true
theorem cornerL_meta_chk_3 : checkRangeAll cornerL_checkNodeMeta 120 40 = true := Eq.refl true
theorem cornerL_meta_chk_7 : checkRangeAll cornerL_checkNodeMeta 280 40 = true := Eq.refl true
theorem cornerL_meta_chk_11 : checkRangeAll cornerL_checkNodeMeta 440 40 = true := Eq.refl true
theorem cornerL_meta_chk_15 : checkRangeAll cornerL_checkNodeMeta 600 40 = true := Eq.refl true
theorem cornerL_meta_chk_19 : checkRangeAll cornerL_checkNodeMeta 760 40 = true := Eq.refl true
theorem cornerL_meta_chk_23 : checkRangeAll cornerL_checkNodeMeta 920 38 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleTails
