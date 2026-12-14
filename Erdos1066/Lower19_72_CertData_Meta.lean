module

public import Erdos1066.Lower19_72_CertData_MetaChk0
public import Erdos1066.Lower19_72_CertData_MetaChk1
public import Erdos1066.Lower19_72_CertData_MetaChk2
public import Erdos1066.Lower19_72_CertData_MetaChk3
public import Erdos1066.Lower19_72_CertData_MetaChk4
public import Erdos1066.Lower19_72_CertData_MetaChk5
public import Erdos1066.Lower19_72_CertData_MetaChk6
public import Erdos1066.Lower19_72_CertData_MetaChk7

@[expose] public section

namespace Erdos1066.Lower19_72.CertDataMeta

open Erdos1066.Lower19_72.OuterCertFast
open Erdos1066.Lower19_72.CertData

theorem legalOut_complete_of_meta {i j em : Nat} {we : Int}
    (hi : i < 510) (hj : j < 510) (hem : em ≤ 2)
    (hexp : expectedEdge (nodeMeta i) (nodeMeta j) em = some we) :
    ∃ e ∈ legalOut i, e.j = j ∧ e.em = em ∧ e.we = we :=
  if h0 : i < 64 then checkExpectedInTrie_sound (checkRange_sound hmeta_legalOut_shard_0 (by omega) i (by omega) h0) hj hem hexp
  else   if h1 : i < 128 then checkExpectedInTrie_sound (checkRange_sound hmeta_legalOut_shard_1 (by omega) i (by omega) h1) hj hem hexp
  else   if h2 : i < 192 then checkExpectedInTrie_sound (checkRange_sound hmeta_legalOut_shard_2 (by omega) i (by omega) h2) hj hem hexp
  else   if h3 : i < 256 then checkExpectedInTrie_sound (checkRange_sound hmeta_legalOut_shard_3 (by omega) i (by omega) h3) hj hem hexp
  else   if h4 : i < 320 then checkExpectedInTrie_sound (checkRange_sound hmeta_legalOut_shard_4 (by omega) i (by omega) h4) hj hem hexp
  else   if h5 : i < 384 then checkExpectedInTrie_sound (checkRange_sound hmeta_legalOut_shard_5 (by omega) i (by omega) h5) hj hem hexp
  else   if h6 : i < 448 then checkExpectedInTrie_sound (checkRange_sound hmeta_legalOut_shard_6 (by omega) i (by omega) h6) hj hem hexp
  else   if h7 : i < 510 then checkExpectedInTrie_sound (checkRange_sound hmeta_legalOut_shard_7 (by omega) i (by omega) h7) hj hem hexp
  else by exfalso; omega

end Erdos1066.Lower19_72.CertDataMeta
