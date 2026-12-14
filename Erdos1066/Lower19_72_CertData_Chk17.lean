module

public import Erdos1066.Lower19_72_CertData_Fast

@[expose] public section

namespace Erdos1066.Lower19_72.CertData

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Erdos1066.Lower19_72.OuterCertFast

theorem hbase_shard_17 :
    checkRange 272 288 4 (fun i =>
      checkBaseList V_cert rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i (legalOut i)) = true := by
  rfl

theorem hstate_shard_17 :
    checkRange 5066 5364 9 (fun u =>
      decide (stateNode u < N_cert) &&
      checkStateAligned V_cert rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
        u (overrides u) (legalOut (stateNode u))) = true := by
  rfl

end Erdos1066.Lower19_72.CertData
