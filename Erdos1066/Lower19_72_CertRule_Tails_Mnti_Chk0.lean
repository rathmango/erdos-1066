module

public import Erdos1066.Lower19_72_CertRule_Tails_Mnti_Data

@[expose] public section

namespace Erdos1066.Lower19_72.CertRuleTails
open Erdos1066.Lower19_72.CertRuleNat
set_option maxRecDepth 200000

theorem mntiR_chk_0 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 0 215 = true := Eq.refl true
theorem mntiR_chk_8 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 1276 159 = true := Eq.refl true
theorem mntiR_chk_16 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 2246 100 = true := Eq.refl true
theorem mntiR_chk_24 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 3075 118 = true := Eq.refl true
theorem mntiR_chk_32 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 3929 133 = true := Eq.refl true
theorem mntiR_chk_40 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 4745 181 = true := Eq.refl true
theorem mntiR_chk_48 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 5514 49 = true := Eq.refl true
theorem mntiR_chk_56 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 6180 73 = true := Eq.refl true
theorem mntiR_chk_64 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 6747 56 = true := Eq.refl true
theorem mntiR_chk_72 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 7389 81 = true := Eq.refl true
theorem mntiR_chk_80 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 8054 136 = true := Eq.refl true
theorem mntiR_chk_88 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 8712 73 = true := Eq.refl true
theorem mntiR_chk_96 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 9399 70 = true := Eq.refl true
theorem mntiR_chk_104 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 9989 95 = true := Eq.refl true
theorem mntiR_chk_112 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 10734 57 = true := Eq.refl true
theorem mntiR_chk_120 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 11251 70 = true := Eq.refl true
theorem mntiR_chk_128 : checkAdjChunk mntiR_N mntiR_vecs mntiR_nodes mntiR_adj mntiR_wits 11794 32 = true := Eq.refl true
theorem mntiR_meta_chk_0 : checkRangeAll mntiR_checkNodeMeta 0 80 = true := Eq.refl true
theorem mntiR_meta_chk_8 : checkRangeAll mntiR_checkNodeMeta 640 80 = true := Eq.refl true
theorem mntiR_meta_chk_16 : checkRangeAll mntiR_checkNodeMeta 1280 80 = true := Eq.refl true
theorem mntiR_meta_chk_24 : checkRangeAll mntiR_checkNodeMeta 1920 80 = true := Eq.refl true
theorem mntiR_meta_chk_32 : checkRangeAll mntiR_checkNodeMeta 2560 80 = true := Eq.refl true
theorem mntiR_meta_chk_40 : checkRangeAll mntiR_checkNodeMeta 3200 80 = true := Eq.refl true
theorem mntiR_meta_chk_48 : checkRangeAll mntiR_checkNodeMeta 3840 80 = true := Eq.refl true
theorem mntiR_meta_chk_56 : checkRangeAll mntiR_checkNodeMeta 4480 80 = true := Eq.refl true
theorem mntiR_meta_chk_64 : checkRangeAll mntiR_checkNodeMeta 5120 80 = true := Eq.refl true
theorem mntiR_meta_chk_72 : checkRangeAll mntiR_checkNodeMeta 5760 80 = true := Eq.refl true
theorem mntiR_meta_chk_80 : checkRangeAll mntiR_checkNodeMeta 6400 80 = true := Eq.refl true
theorem mntiR_meta_chk_88 : checkRangeAll mntiR_checkNodeMeta 7040 80 = true := Eq.refl true
theorem mntiR_meta_chk_96 : checkRangeAll mntiR_checkNodeMeta 7680 80 = true := Eq.refl true
theorem mntiR_meta_chk_104 : checkRangeAll mntiR_checkNodeMeta 8320 80 = true := Eq.refl true
theorem mntiR_meta_chk_112 : checkRangeAll mntiR_checkNodeMeta 8960 80 = true := Eq.refl true
theorem mntiR_meta_chk_120 : checkRangeAll mntiR_checkNodeMeta 9600 80 = true := Eq.refl true
theorem mntiR_meta_chk_128 : checkRangeAll mntiR_checkNodeMeta 10240 80 = true := Eq.refl true
theorem mntiR_meta_chk_136 : checkRangeAll mntiR_checkNodeMeta 10880 80 = true := Eq.refl true
theorem mntiR_meta_chk_144 : checkRangeAll mntiR_checkNodeMeta 11520 80 = true := Eq.refl true
theorem mntiR_pa_chk_0 : checkRangeAll mntiR_checkPhaseA 0 60 = true := Eq.refl true
theorem mntiR_pa_chk_8 : checkRangeAll mntiR_checkPhaseA 480 60 = true := Eq.refl true
theorem mntiR_r0_chk_0 : checkRangeAll mntiR_checkR0 0 60 = true := Eq.refl true
theorem mntiR_pb_chk_0 : checkRangeAll mntiR_checkPhaseB 0 80 = true := Eq.refl true
theorem mntiR_pb_chk_8 : checkRangeAll mntiR_checkPhaseB 640 80 = true := Eq.refl true
theorem mntiR_pb_chk_16 : checkRangeAll mntiR_checkPhaseB 1280 80 = true := Eq.refl true

end Erdos1066.Lower19_72.CertRuleTails
