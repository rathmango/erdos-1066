module

public import Erdos1066.Lower19_72_CertData_Chk0
public import Erdos1066.Lower19_72_CertData_Chk1
public import Erdos1066.Lower19_72_CertData_Chk2
public import Erdos1066.Lower19_72_CertData_Chk3
public import Erdos1066.Lower19_72_CertData_Chk4
public import Erdos1066.Lower19_72_CertData_Chk5
public import Erdos1066.Lower19_72_CertData_Chk6
public import Erdos1066.Lower19_72_CertData_Chk7
public import Erdos1066.Lower19_72_CertData_Chk8
public import Erdos1066.Lower19_72_CertData_Chk9
public import Erdos1066.Lower19_72_CertData_Chk10
public import Erdos1066.Lower19_72_CertData_Chk11
public import Erdos1066.Lower19_72_CertData_Chk12
public import Erdos1066.Lower19_72_CertData_Chk13
public import Erdos1066.Lower19_72_CertData_Chk14
public import Erdos1066.Lower19_72_CertData_Chk15
public import Erdos1066.Lower19_72_CertData_Chk16
public import Erdos1066.Lower19_72_CertData_Chk17
public import Erdos1066.Lower19_72_CertData_Chk18
public import Erdos1066.Lower19_72_CertData_Chk19
public import Erdos1066.Lower19_72_CertData_Chk20
public import Erdos1066.Lower19_72_CertData_Chk21
public import Erdos1066.Lower19_72_CertData_Chk22
public import Erdos1066.Lower19_72_CertData_Chk23
public import Erdos1066.Lower19_72_CertData_Chk24
public import Erdos1066.Lower19_72_CertData_Chk25
public import Erdos1066.Lower19_72_CertData_Chk26
public import Erdos1066.Lower19_72_CertData_Chk27
public import Erdos1066.Lower19_72_CertData_Chk28
public import Erdos1066.Lower19_72_CertData_Chk29
public import Erdos1066.Lower19_72_CertData_Chk30
public import Erdos1066.Lower19_72_CertData_Chk31

@[expose] public section

namespace Erdos1066.Lower19_72.CertData

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Erdos1066.Lower19_72.OuterCertFast

theorem hbase_all_cert : ∀ i < N_cert,
    checkBaseList V_cert rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet i (legalOut i) = true :=
  fun i hi =>
  if h0 : i < 16 then checkRange_sound hbase_shard_0 (by omega) i (by omega) h0
  else   if h1 : i < 32 then checkRange_sound hbase_shard_1 (by omega) i (by omega) h1
  else   if h2 : i < 48 then checkRange_sound hbase_shard_2 (by omega) i (by omega) h2
  else   if h3 : i < 64 then checkRange_sound hbase_shard_3 (by omega) i (by omega) h3
  else   if h4 : i < 80 then checkRange_sound hbase_shard_4 (by omega) i (by omega) h4
  else   if h5 : i < 96 then checkRange_sound hbase_shard_5 (by omega) i (by omega) h5
  else   if h6 : i < 112 then checkRange_sound hbase_shard_6 (by omega) i (by omega) h6
  else   if h7 : i < 128 then checkRange_sound hbase_shard_7 (by omega) i (by omega) h7
  else   if h8 : i < 144 then checkRange_sound hbase_shard_8 (by omega) i (by omega) h8
  else   if h9 : i < 160 then checkRange_sound hbase_shard_9 (by omega) i (by omega) h9
  else   if h10 : i < 176 then checkRange_sound hbase_shard_10 (by omega) i (by omega) h10
  else   if h11 : i < 192 then checkRange_sound hbase_shard_11 (by omega) i (by omega) h11
  else   if h12 : i < 208 then checkRange_sound hbase_shard_12 (by omega) i (by omega) h12
  else   if h13 : i < 224 then checkRange_sound hbase_shard_13 (by omega) i (by omega) h13
  else   if h14 : i < 240 then checkRange_sound hbase_shard_14 (by omega) i (by omega) h14
  else   if h15 : i < 256 then checkRange_sound hbase_shard_15 (by omega) i (by omega) h15
  else   if h16 : i < 272 then checkRange_sound hbase_shard_16 (by omega) i (by omega) h16
  else   if h17 : i < 288 then checkRange_sound hbase_shard_17 (by omega) i (by omega) h17
  else   if h18 : i < 304 then checkRange_sound hbase_shard_18 (by omega) i (by omega) h18
  else   if h19 : i < 320 then checkRange_sound hbase_shard_19 (by omega) i (by omega) h19
  else   if h20 : i < 336 then checkRange_sound hbase_shard_20 (by omega) i (by omega) h20
  else   if h21 : i < 352 then checkRange_sound hbase_shard_21 (by omega) i (by omega) h21
  else   if h22 : i < 368 then checkRange_sound hbase_shard_22 (by omega) i (by omega) h22
  else   if h23 : i < 384 then checkRange_sound hbase_shard_23 (by omega) i (by omega) h23
  else   if h24 : i < 400 then checkRange_sound hbase_shard_24 (by omega) i (by omega) h24
  else   if h25 : i < 416 then checkRange_sound hbase_shard_25 (by omega) i (by omega) h25
  else   if h26 : i < 432 then checkRange_sound hbase_shard_26 (by omega) i (by omega) h26
  else   if h27 : i < 448 then checkRange_sound hbase_shard_27 (by omega) i (by omega) h27
  else   if h28 : i < 464 then checkRange_sound hbase_shard_28 (by omega) i (by omega) h28
  else   if h29 : i < 480 then checkRange_sound hbase_shard_29 (by omega) i (by omega) h29
  else   if h30 : i < 496 then checkRange_sound hbase_shard_30 (by omega) i (by omega) h30
  else   if h31 : i < 510 then checkRange_sound hbase_shard_31 (by omega) i (by omega) h31
  else by
    have hge : ¬ i < 510 := by omega
    have h0 : ¬ i < 128 := by omega
    have h1 : ¬ i < 256 := by omega
    have h2 : ¬ i < 384 := by omega
    simp [legalOut, h0, h1, h2, hge, checkBaseList]

theorem hstate_all_cert : ∀ u < V_cert,
    stateNode u < N_cert ∧
    checkStateSorted V_cert rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet
      u (overrides u) (legalOut (stateNode u)) = true :=
  fun u hu =>
  if h0 : u < 298 then by
    have hc := checkRange_sound hstate_shard_0 (by omega) u (by omega) h0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h1 : u < 596 then by
    have hc := checkRange_sound hstate_shard_1 (by omega) u (by omega) h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h2 : u < 894 then by
    have hc := checkRange_sound hstate_shard_2 (by omega) u (by omega) h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h3 : u < 1192 then by
    have hc := checkRange_sound hstate_shard_3 (by omega) u (by omega) h3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h4 : u < 1490 then by
    have hc := checkRange_sound hstate_shard_4 (by omega) u (by omega) h4
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h5 : u < 1788 then by
    have hc := checkRange_sound hstate_shard_5 (by omega) u (by omega) h5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h6 : u < 2086 then by
    have hc := checkRange_sound hstate_shard_6 (by omega) u (by omega) h6
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h7 : u < 2384 then by
    have hc := checkRange_sound hstate_shard_7 (by omega) u (by omega) h7
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h8 : u < 2682 then by
    have hc := checkRange_sound hstate_shard_8 (by omega) u (by omega) h8
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h9 : u < 2980 then by
    have hc := checkRange_sound hstate_shard_9 (by omega) u (by omega) h9
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h10 : u < 3278 then by
    have hc := checkRange_sound hstate_shard_10 (by omega) u (by omega) h10
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h11 : u < 3576 then by
    have hc := checkRange_sound hstate_shard_11 (by omega) u (by omega) h11
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h12 : u < 3874 then by
    have hc := checkRange_sound hstate_shard_12 (by omega) u (by omega) h12
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h13 : u < 4172 then by
    have hc := checkRange_sound hstate_shard_13 (by omega) u (by omega) h13
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h14 : u < 4470 then by
    have hc := checkRange_sound hstate_shard_14 (by omega) u (by omega) h14
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h15 : u < 4768 then by
    have hc := checkRange_sound hstate_shard_15 (by omega) u (by omega) h15
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h16 : u < 5066 then by
    have hc := checkRange_sound hstate_shard_16 (by omega) u (by omega) h16
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h17 : u < 5364 then by
    have hc := checkRange_sound hstate_shard_17 (by omega) u (by omega) h17
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h18 : u < 5662 then by
    have hc := checkRange_sound hstate_shard_18 (by omega) u (by omega) h18
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h19 : u < 5960 then by
    have hc := checkRange_sound hstate_shard_19 (by omega) u (by omega) h19
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h20 : u < 6258 then by
    have hc := checkRange_sound hstate_shard_20 (by omega) u (by omega) h20
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h21 : u < 6556 then by
    have hc := checkRange_sound hstate_shard_21 (by omega) u (by omega) h21
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h22 : u < 6854 then by
    have hc := checkRange_sound hstate_shard_22 (by omega) u (by omega) h22
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h23 : u < 7152 then by
    have hc := checkRange_sound hstate_shard_23 (by omega) u (by omega) h23
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h24 : u < 7450 then by
    have hc := checkRange_sound hstate_shard_24 (by omega) u (by omega) h24
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h25 : u < 7748 then by
    have hc := checkRange_sound hstate_shard_25 (by omega) u (by omega) h25
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h26 : u < 8046 then by
    have hc := checkRange_sound hstate_shard_26 (by omega) u (by omega) h26
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h27 : u < 8344 then by
    have hc := checkRange_sound hstate_shard_27 (by omega) u (by omega) h27
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h28 : u < 8642 then by
    have hc := checkRange_sound hstate_shard_28 (by omega) u (by omega) h28
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h29 : u < 8940 then by
    have hc := checkRange_sound hstate_shard_29 (by omega) u (by omega) h29
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h30 : u < 9238 then by
    have hc := checkRange_sound hstate_shard_30 (by omega) u (by omega) h30
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else   if h31 : u < 9531 then by
    have hc := checkRange_sound hstate_shard_31 (by omega) u (by omega) h31
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩
  else by
    unfold V_cert at hu
    have hge : 9531 ≤ u := by omega
    have hpad : checkRange 9531 10044 10 (fun u => decide (stateNode u < N_cert) && checkStateAligned V_cert rightAnc leftAnc stateNode stateLen stateHist W_node phi ruleGet u (overrides u) (legalOut (stateNode u))) = true := by rfl
    have hc := checkRange_sound hpad (by omega) u hge hu
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1, checkStateSorted_of_aligned hc.2⟩

end Erdos1066.Lower19_72.CertData
