module

public import Erdos1066.Lower19_72_CertChord_Base

@[expose] public section

namespace Erdos1066.Lower19_72.CertChord

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.CertData

theorem hchord_shard_13 :
    checkRange 13494 14532 11 (fun rid =>
      match ruleGet rid with
      | none => false
      | some rule => checkRuleChordCertFast nodeGeom rule (ruleCerts rid)) = true := by
  rfl

end Erdos1066.Lower19_72.CertChord
