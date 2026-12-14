module

public import Erdos1066.Lower19_72_R34CData

@[expose] public section

namespace Steps.Corner.Repair.End34
theorem cert {i g : ℕ} (hi : i ∈ Edge.ids 353) (hg : holes g i = true) : quick i g = true := by
  have hm : g ∈ [4143,4144,4146,4147,4148,4160] := by
    simp [holes] at hg
    simp
    tauto
  simp only [Edge.ids,List.mem_cons,List.not_mem_nil,or_false] at hi hm
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
  · exact t4g4143
  · exact t4g4144
  · exact t4g4146
  · exact t4g4147
  · exact t4g4148
  · exact t4g4160
  · exact t7g4143
  · exact t7g4144
  · exact t7g4146
  · exact t7g4147
  · exact t7g4148
  · exact t7g4160
  · exact t8g4143
  · exact t8g4144
  · exact t8g4146
  · exact t8g4147
  · exact t8g4148
  · exact t8g4160
  · exact t9g4143
  · exact t9g4144
  · exact t9g4146
  · exact t9g4147
  · exact t9g4148
  · exact t9g4160
  · exact t13g4143
  · exact t13g4144
  · exact t13g4146
  · exact t13g4147
  · exact t13g4148
  · exact t13g4160
  · exact t14g4143
  · exact t14g4144
  · exact t14g4146
  · exact t14g4147
  · exact t14g4148
  · exact t14g4160
  · exact t15g4143
  · exact t15g4144
  · exact t15g4146
  · exact t15g4147
  · exact t15g4148
  · exact t15g4160
  · exact t16g4143
  · exact t16g4144
  · exact t16g4146
  · exact t16g4147
  · exact t16g4148
  · exact t16g4160
  · exact t17g4143
  · exact t17g4144
  · exact t17g4146
  · exact t17g4147
  · exact t17g4148
  · exact t17g4160
