import OMAStatements.S_mo_93337

theorem OMA.solution : type_of% @OMA.S_mo_93337.main := by
  intro a b c d hab hcross
  have hprod : (a*d) * (b*c) = (a*b) ^ 2 := by
    calc
      (a*d) * (b*c) = (a*b) * (c*d) := by ring
      _ = (a*b) ^ 2 := by rw [← hab, pow_two]
  have heq : (a*d) ^ 2 + (a*b) ^ 2 = 0 := by
    rw [← hprod]
    linear_combination (a*d) * hcross
  have hz : a*d = 0 := by nlinarith [sq_nonneg (a*b)]
  linarith
