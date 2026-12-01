import OMAStatements.S_mo_120545

theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x h1 h2
  rw [div_add_div _ _ h1 h2, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · linarith
    · exact absurd h (mul_ne_zero h1 h2)
  · intro h; left; linarith
