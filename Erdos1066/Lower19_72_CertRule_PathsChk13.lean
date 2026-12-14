module

public import Erdos1066.Lower19_72_CertRule_PathsBase

@[expose] public section

namespace Erdos1066.Lower19_72.CertRule

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.CertData

theorem hpath_shard_13 :
    checkRange 13494 14532 11 (fun rid =>
      match ruleGet rid with
      | none => false
      | some rule => checkRulePathDirect nodeT0 poolGet edgeOK rule (rulePids rid)) = true := by
  rfl

end Erdos1066.Lower19_72.CertRule
