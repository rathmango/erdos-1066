module

public import Erdos1066.Lower19_72_CertData_MetaBase

@[expose] public section

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Erdos1066.Lower19_72.CertDataMeta

open Erdos1066.Lower19_72.CertData

theorem hmeta_legalOut_shard_4 :
    checkRange 256 320 6 checkExpectedInTrie = true := by
  rfl

end Erdos1066.Lower19_72.CertDataMeta
