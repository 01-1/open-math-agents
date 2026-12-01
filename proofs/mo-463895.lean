import OMAStatements.S_mo_463895

theorem OMA.solution : type_of% @OMA.S_mo_463895.main := by
  intro q
  refine ⟨?_, fun a b h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_463895.M, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A 0 0) h
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A 0 1) h
    simp [OMA.S_mo_463895.M] at h00 h01
    exact ⟨h00, h01⟩
