module

public import Erdos1066.Lower19_72_CertChord_Chk0
public import Erdos1066.Lower19_72_CertChord_Chk1
public import Erdos1066.Lower19_72_CertChord_Chk2
public import Erdos1066.Lower19_72_CertChord_Chk3
public import Erdos1066.Lower19_72_CertChord_Chk4
public import Erdos1066.Lower19_72_CertChord_Chk5
public import Erdos1066.Lower19_72_CertChord_Chk6
public import Erdos1066.Lower19_72_CertChord_Chk7
public import Erdos1066.Lower19_72_CertChord_Chk8
public import Erdos1066.Lower19_72_CertChord_Chk9
public import Erdos1066.Lower19_72_CertChord_Chk10
public import Erdos1066.Lower19_72_CertChord_Chk11
public import Erdos1066.Lower19_72_CertChord_Chk12
public import Erdos1066.Lower19_72_CertChord_Chk13
public import Erdos1066.Lower19_72_CertChord_Chk14
public import Erdos1066.Lower19_72_CertChord_Chk15

@[expose] public section

namespace Erdos1066.Lower19_72.CertChord

open Erdos1066.Lower19_72.CertCheck
open Erdos1066.Lower19_72.OuterChordWindow
open Erdos1066.Lower19_72.CertData

theorem hchord_all_cert : ∀ rid rule, ruleGet rid = some rule →
    checkRuleChordCert nodeGeom rule (ruleCerts rid) = true :=
  fun rid rule hget =>
  let hlt : rid < R_cert := ruleGet_lt hget
  if h0 : rid < 1038 then by
    have hc := checkRange_sound hchord_shard_0 (by omega) rid (by omega) h0
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h1 : rid < 2076 then by
    have hc := checkRange_sound hchord_shard_1 (by omega) rid (by omega) h1
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h2 : rid < 3114 then by
    have hc := checkRange_sound hchord_shard_2 (by omega) rid (by omega) h2
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h3 : rid < 4152 then by
    have hc := checkRange_sound hchord_shard_3 (by omega) rid (by omega) h3
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h4 : rid < 5190 then by
    have hc := checkRange_sound hchord_shard_4 (by omega) rid (by omega) h4
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h5 : rid < 6228 then by
    have hc := checkRange_sound hchord_shard_5 (by omega) rid (by omega) h5
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h6 : rid < 7266 then by
    have hc := checkRange_sound hchord_shard_6 (by omega) rid (by omega) h6
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h7 : rid < 8304 then by
    have hc := checkRange_sound hchord_shard_7 (by omega) rid (by omega) h7
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h8 : rid < 9342 then by
    have hc := checkRange_sound hchord_shard_8 (by omega) rid (by omega) h8
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h9 : rid < 10380 then by
    have hc := checkRange_sound hchord_shard_9 (by omega) rid (by omega) h9
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h10 : rid < 11418 then by
    have hc := checkRange_sound hchord_shard_10 (by omega) rid (by omega) h10
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h11 : rid < 12456 then by
    have hc := checkRange_sound hchord_shard_11 (by omega) rid (by omega) h11
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h12 : rid < 13494 then by
    have hc := checkRange_sound hchord_shard_12 (by omega) rid (by omega) h12
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h13 : rid < 14532 then by
    have hc := checkRange_sound hchord_shard_13 (by omega) rid (by omega) h13
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h14 : rid < 15570 then by
    have hc := checkRange_sound hchord_shard_14 (by omega) rid (by omega) h14
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else   if h15 : rid < 16607 then by
    have hc := checkRange_sound hchord_shard_15 (by omega) rid (by omega) h15
    simp only [hget] at hc
    exact checkRuleChordCert_of_fast nodeGeom rule (ruleCerts rid) hc
  else by
    unfold R_cert at hlt
    omega

end Erdos1066.Lower19_72.CertChord
