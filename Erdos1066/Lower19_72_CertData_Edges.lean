module

public import Erdos1066.Lower19_72_CertData_LO0
public import Erdos1066.Lower19_72_CertData_LO1
public import Erdos1066.Lower19_72_CertData_LO2
public import Erdos1066.Lower19_72_CertData_LO3
public import Erdos1066.Lower19_72_CertData_OV0
public import Erdos1066.Lower19_72_CertData_OV1
public import Erdos1066.Lower19_72_CertData_OV2
public import Erdos1066.Lower19_72_CertData_OV3
public import Erdos1066.Lower19_72_CertData_OV4
public import Erdos1066.Lower19_72_CertData_OV5
public import Erdos1066.Lower19_72_CertData_OV6
public import Erdos1066.Lower19_72_CertData_OV7

@[expose] public section

namespace Erdos1066.Lower19_72.CertData

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Erdos1066.Lower19_72.OuterCertFast

def legalOut (i : Nat) : List BaseEdge :=
  if i < 128 then legalOutShard0.get i
  else if i < 256 then legalOutShard1.get (i - 128)
  else if i < 384 then legalOutShard2.get (i - 256)
  else if i < 510 then legalOutShard3.get (i - 384)
  else []

def overrides (u : Nat) : List (Nat × Nat × Nat × Nat) :=
  if u < 1192 then overrideShard0.get u
  else   if u < 2384 then overrideShard1.get (u - 1192)
  else   if u < 3576 then overrideShard2.get (u - 2384)
  else   if u < 4768 then overrideShard3.get (u - 3576)
  else   if u < 5960 then overrideShard4.get (u - 4768)
  else   if u < 7152 then overrideShard5.get (u - 5960)
  else   if u < 8344 then overrideShard6.get (u - 7152)
  else   if u < 9531 then overrideShard7.get (u - 8344)
  else []

end Erdos1066.Lower19_72.CertData
