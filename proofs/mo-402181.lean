import OMAStatements.S_mo_402181

theorem OMA.solution : type_of% @OMA.S_mo_402181.main := by
  intro y t w hw
  constructor
  · convert ((hw.pow 2).sub_const y).pow 2 using 1 <;> first | rfl | (simp only [Pi.pow_apply]; ring)
  · nlinarith [mul_nonneg (sq_nonneg (w t)) (sq_nonneg (w t ^ 2 - y))]
