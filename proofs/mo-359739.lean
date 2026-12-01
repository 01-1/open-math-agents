import OMAStatements.S_mo_359739

theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero => simp [OMA.S_mo_359739.u]
  | succ n ih =>
    have h0 : 0 ≤ OMA.S_mo_359739.u n := by
      have : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
      linarith
    have h1 : (1 : ℝ) ≤ OMA.S_mo_359739.u n := by
      have : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
      linarith
    have he := Real.quadratic_le_exp_of_nonneg h0
    simp only [OMA.S_mo_359739.u]
    push_cast
    nlinarith
