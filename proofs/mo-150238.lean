import OMAStatements.S_mo_150238

open OMA.S_mo_150238 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_150238.main := by
  constructor
  · intro t
    refine ⟨?_, ?_, rfl⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M, N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply])
  · intro b
    refine ⟨max 0 (1 - b), le_max_left _ _, ?_⟩
    change -max 0 (1 - b) < b
    linarith [le_max_right (0 : ℝ) (1 - b)]
