import OMAStatements.S_mo_437250

theorem OMA.solution : type_of% @OMA.S_mo_437250.main := by
  intro K _ q n m b₁ b₂ w₁ w₂ hb hn hm
  apply mul_left_cancel₀ hb
  linear_combination w₂ ^ (q ^ m) * hn - w₂ ^ (q ^ n) * hm
