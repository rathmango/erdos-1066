module

public import Erdos1066.Lower19_72_CertRule_PathsChk0
public import Erdos1066.Lower19_72_CertRule_PathsChk1
public import Erdos1066.Lower19_72_CertRule_PathsChk2
public import Erdos1066.Lower19_72_CertRule_PathsChk3
public import Erdos1066.Lower19_72_CertRule_PathsChk4
public import Erdos1066.Lower19_72_CertRule_PathsChk5
public import Erdos1066.Lower19_72_CertRule_PathsChk6
public import Erdos1066.Lower19_72_CertRule_PathsChk7
public import Erdos1066.Lower19_72_CertRule_PathsChk8
public import Erdos1066.Lower19_72_CertRule_PathsChk9
public import Erdos1066.Lower19_72_CertRule_PathsChk10
public import Erdos1066.Lower19_72_CertRule_PathsChk11
public import Erdos1066.Lower19_72_CertRule_PathsChk12
public import Erdos1066.Lower19_72_CertRule_PathsChk13
public import Erdos1066.Lower19_72_CertRule_PathsChk14
public import Erdos1066.Lower19_72_CertRule_PathsChk15

@[expose] public section

namespace Erdos1066.Lower19_72.CertRule

open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterWindowRefute
open Erdos1066.Lower19_72.CertData

theorem hrule_path_all_cert : ∀ rid rule, ruleGet rid = some rule →
    checkRulePathDirect nodeT0 poolGet edgeOK rule (rulePids rid) = true :=
  fun rid rule hget =>
  let hlt : rid < R_cert := ruleGet_lt hget
  if h0 : rid < 1038 then by
    have hc := checkRange_sound hpath_shard_0 (by omega) rid (by omega) h0
    simpa [hget] using hc
  else   if h1 : rid < 2076 then by
    have hc := checkRange_sound hpath_shard_1 (by omega) rid (by omega) h1
    simpa [hget] using hc
  else   if h2 : rid < 3114 then by
    have hc := checkRange_sound hpath_shard_2 (by omega) rid (by omega) h2
    simpa [hget] using hc
  else   if h3 : rid < 4152 then by
    have hc := checkRange_sound hpath_shard_3 (by omega) rid (by omega) h3
    simpa [hget] using hc
  else   if h4 : rid < 5190 then by
    have hc := checkRange_sound hpath_shard_4 (by omega) rid (by omega) h4
    simpa [hget] using hc
  else   if h5 : rid < 6228 then by
    have hc := checkRange_sound hpath_shard_5 (by omega) rid (by omega) h5
    simpa [hget] using hc
  else   if h6 : rid < 7266 then by
    have hc := checkRange_sound hpath_shard_6 (by omega) rid (by omega) h6
    simpa [hget] using hc
  else   if h7 : rid < 8304 then by
    have hc := checkRange_sound hpath_shard_7 (by omega) rid (by omega) h7
    simpa [hget] using hc
  else   if h8 : rid < 9342 then by
    have hc := checkRange_sound hpath_shard_8 (by omega) rid (by omega) h8
    simpa [hget] using hc
  else   if h9 : rid < 10380 then by
    have hc := checkRange_sound hpath_shard_9 (by omega) rid (by omega) h9
    simpa [hget] using hc
  else   if h10 : rid < 11418 then by
    have hc := checkRange_sound hpath_shard_10 (by omega) rid (by omega) h10
    simpa [hget] using hc
  else   if h11 : rid < 12456 then by
    have hc := checkRange_sound hpath_shard_11 (by omega) rid (by omega) h11
    simpa [hget] using hc
  else   if h12 : rid < 13494 then by
    have hc := checkRange_sound hpath_shard_12 (by omega) rid (by omega) h12
    simpa [hget] using hc
  else   if h13 : rid < 14532 then by
    have hc := checkRange_sound hpath_shard_13 (by omega) rid (by omega) h13
    simpa [hget] using hc
  else   if h14 : rid < 15570 then by
    have hc := checkRange_sound hpath_shard_14 (by omega) rid (by omega) h14
    simpa [hget] using hc
  else   if h15 : rid < 16607 then by
    have hc := checkRange_sound hpath_shard_15 (by omega) rid (by omega) h15
    simpa [hget] using hc
  else by
    unfold R_cert at hlt
    omega

end Erdos1066.Lower19_72.CertRule
