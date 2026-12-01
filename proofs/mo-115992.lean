import OMAStatements.S_mo_115992

theorem OMA.solution : type_of% @OMA.S_mo_115992.main := by
  refine ⟨fun x => ?_, fun x h0 h1 => ?_, ?_⟩
  · rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
    · simp; ring
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  · rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1/2)]
  · norm_num [abs_of_neg]
