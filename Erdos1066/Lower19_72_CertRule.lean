module

public import Erdos1066.Lower19_72_CertRule_Direct
public import Erdos1066.Lower19_72_CertRule_Clean01
public import Erdos1066.Lower19_72_CertRule_EndA
public import Erdos1066.Lower19_72_CertRule_Ch2A
public import Erdos1066.Lower19_72_CertRule_Ch2B
public import Erdos1066.Lower19_72_CertRule_M5i
public import Erdos1066.Lower19_72_CertRule_Mnti
public import Erdos1066.Lower19_72_CertRule_S3
public import Erdos1066.Lower19_72_CertRule_Tails

@[expose] public section

/-!
# Umbrella Re-Export: Complete Pure-Kernel `19 / 72` DAG Edge & Tail Certificates

Re-exports all 8 canonical DAG edge certificate families covering `4,534 / 4,534` (`100%`)
of all canonical DAG transitions plus all 8 single-interval tail-refutation certificates:

1. `Lower19_72_CertRule_Direct`   (`444` edges: `411 merged1` + `33 clean_h0` `D=2` / `triD1`)
2. `Lower19_72_CertRule_Clean01`  (`2,075` edges: `clean_h0`, `clean_h1`, `m5e`, `mnte`, + `255` `LR` self-refutations)
3. `Lower19_72_CertRule_EndA`     (`716` edges: `A5`, `Ant`, `E5_5`, `E5_nt`, `Ent_5`, `Ent_nt`)
4. `Lower19_72_CertRule_Ch2A`     (`513` edges across `40` `ch2A` cids)
5. `Lower19_72_CertRule_Ch2B`     (`302` edges across `15` `ch2B` cids + `90` `Rm=2, age<2` close0 refutations)
6. `Lower19_72_CertRule_M5i`      (`364` edges across `17` `m5i` cids, both `deg ≤ 5` budget & `deg = 6` hex)
7. `Lower19_72_CertRule_Mnti`     (`87` edges across `24` `mnti` cids, both `forbid_33` & `only_33`)
8. `Lower19_72_CertRule_S3`       (`33` edges across `7` `S3_hi` cids, all 4 branches `1A`/`1B`/`2`/`3`)
9. `Lower19_72_CertRule_Tails`    (all 8 single-interval tail-refutation certificates)

Zero `sorry`, zero `native_decide`, standard Lean 4 kernel axioms only.
-/
