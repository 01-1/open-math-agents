import OMAStatements.S_mo_431214

theorem OMA.solution : type_of% @OMA.S_mo_431214.main := by
  intro a b c l u
  have h : (∫ x in l..u, (a*x^2+b*x+c)) = a * ((u^3 - l^3)/3) + b * ((u^2 - l^2)/2) + c * (u - l) := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · simp [integral_pow]
      ring
    all_goals first
      | exact ((continuous_const.mul (continuous_pow 2))).intervalIntegrable _ _
      | exact ((continuous_const.mul continuous_id)).intervalIntegrable _ _
      | exact continuous_const.intervalIntegrable _ _
      | exact ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [h]; ring
