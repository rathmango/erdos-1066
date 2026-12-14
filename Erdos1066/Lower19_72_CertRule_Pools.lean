module

public import Erdos1066.Lower19_72_CertRule_Pools0
public import Erdos1066.Lower19_72_CertRule_Pools1
public import Erdos1066.Lower19_72_CertRule_Pools2
public import Erdos1066.Lower19_72_CertRule_Pools3
public import Erdos1066.Lower19_72_CertRule_Pools4
public import Erdos1066.Lower19_72_CertRule_Pools5
public import Erdos1066.Lower19_72_CertRule_Pools6
public import Erdos1066.Lower19_72_CertRule_Pools7

@[expose] public section

/-!
# Verified `19 / 72` Prefix-DAG Pool Table (`M_pools = 2570`)

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace Erdos1066.Lower19_72.CertRule

open Erdos1066.Lower19_72.DPEval
open Erdos1066.Lower19_72.OuterCertRunner

abbrev M_pools : Nat := 2570

def poolGet (pid : Nat) : JuncPool × Bool :=
  if pid < 322 then poolShard0.get pid
  else   if pid < 644 then poolShard1.get (pid - 322)
  else   if pid < 966 then poolShard2.get (pid - 644)
  else   if pid < 1288 then poolShard3.get (pid - 966)
  else   if pid < 1610 then poolShard4.get (pid - 1288)
  else   if pid < 1932 then poolShard5.get (pid - 1610)
  else   if pid < 2254 then poolShard6.get (pid - 1932)
  else   if pid < 2570 then poolShard7.get (pid - 2254)
  else (.std [], false)

end Erdos1066.Lower19_72.CertRule
