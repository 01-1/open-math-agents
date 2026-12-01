import OMAStatements.S_mo_124923

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have h0 : OMA.S_mo_124923.e0 (x * (0:ℝ) ^ 0) = (1 - x)⁻¹ := by
    unfold OMA.S_mo_124923.e0
    rw [pow_zero, mul_one, tsum_geometric_of_abs_lt_one hx]
  have h1 : ∀ i ≠ 0, OMA.S_mo_124923.e0 (x * (0:ℝ) ^ i) = 1 := by
    intro i hi
    unfold OMA.S_mo_124923.e0
    rw [zero_pow hi, mul_zero, tsum_geometric_of_lt_one (le_refl 0) zero_lt_one]
    norm_num
  rw [← h0]
  exact hasProd_single 0 h1
