import OMAStatements.S_mo_350690

theorem OMA.solution : type_of% @OMA.S_mo_350690.main := by
  intro n hn x h
  have h2 := hasDerivAt_pow n x
  have he := h.unique h2
  have hx : x ^ (n - 1) = 0 := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rcases mul_eq_zero.mp he.symm with h' | h'
    · exact absurd h' hn0
    · exact h'
  have : x = 0 := pow_eq_zero_iff (by omega) |>.mp hx
  rw [this, zero_pow (by omega)]
