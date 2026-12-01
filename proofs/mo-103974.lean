import OMAStatements.S_mo_103974

theorem OMA.solution : type_of% @OMA.S_mo_103974.main := by
  intro a b c k hk hab x hx
  by_contra! hxr
  have hb : ‖Complex.exp (-x)‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero, Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith)
  have hc : ‖Complex.exp (-((k : ℂ)*x))‖ ≤ 1 := by
    rw [Complex.norm_exp, ← Real.exp_zero, Complex.neg_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hb' : (-(b*Complex.exp (-x))).re ≤ ‖b‖ := calc
    _ ≤ ‖-(b*Complex.exp (-x))‖ := Complex.re_le_norm _
    _ ≤ ‖b‖ := by
      rw [norm_neg, norm_mul]
      simpa using mul_le_mul_of_nonneg_left hb (norm_nonneg b)
  have hc' : (-(c*Complex.exp (-((k:ℂ)*x)))).re ≤ ‖c‖ := calc
    _ ≤ ‖-(c*Complex.exp (-((k:ℂ)*x)))‖ := Complex.re_le_norm _
    _ ≤ ‖c‖ := by
      rw [norm_neg, norm_mul]
      simpa using mul_le_mul_of_nonneg_left hc (norm_nonneg c)
  have hre := congrArg Complex.re hx
  simp only [Complex.add_re, Complex.zero_re] at hre
  simp only [Complex.neg_re] at hb' hc'
  linarith
