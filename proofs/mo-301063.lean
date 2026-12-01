import OMAStatements.S_mo_301063

theorem OMA.solution : type_of% @OMA.S_mo_301063.main := by
  intro n A
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose]
  simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  norm_num
  ring
