import OMAStatements.S_mo_282404

theorem OMA.solution : type_of% @OMA.S_mo_282404.main := by
  intro n V w v
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
