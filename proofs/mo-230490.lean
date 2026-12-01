import OMAStatements.S_mo_230490

theorem OMA.solution : type_of% @OMA.S_mo_230490.main := by
  intro K _ a x y ha
  constructor
  · intro h
    have hx : x ≠ 0 := left_ne_zero_of_mul (h ▸ ha)
    exact ⟨hx, (eq_div_iff hx).2 (by rwa [mul_comm])⟩
  · rintro ⟨hx, hy⟩
    rw [hy, mul_comm, div_mul_cancel₀ _ hx]
