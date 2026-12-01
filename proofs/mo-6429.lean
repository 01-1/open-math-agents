import OMAStatements.S_mo_6429

theorem OMA.solution : type_of% @OMA.S_mo_6429.main := by
  intro h
  obtain ⟨A, hA⟩ := h id 2
  have h00 := hA 0 0
  have h11 := hA 1 1
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    id_eq, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    zero_add] at h00 h11
  have heq : (1 : ℂ) * 1 = (1 + 1) * (1 + 1) := by
    rw [← h00, ← h11, mul_comm]
  norm_num at heq
