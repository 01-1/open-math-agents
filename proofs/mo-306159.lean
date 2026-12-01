import OMAStatements.S_mo_306159

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306159.main) := by
  intro h
  obtain ⟨A, B, hAB⟩ := h (Fin 4) (fun _ => 1 / 4) (fun _ => by norm_num)
    (by simp [Fin.sum_univ_four])
    ![-3, -1, 1, 3] ![1, -1, -1, 1] ![-1, 3, -3, 1]
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij)
    (by simp [Fin.sum_univ_four])
    (by simp [Fin.sum_univ_four])
    (by simp [Fin.sum_univ_four])
  have h0 := hAB 0
  have h1 := hAB 1
  have h2 := hAB 2
  have h3 := hAB 3
  simp at h0 h1 h2 h3
  linarith
