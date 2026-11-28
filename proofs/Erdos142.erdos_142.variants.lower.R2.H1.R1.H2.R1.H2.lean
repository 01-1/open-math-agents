import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1

-- For large j the term exp(-c * (log (log (4^j)))^(1+eta)) is at most (j * log 4)^(-2),
-- a constant multiple of j^(-2), and that is summable.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1.H2 := by
  intro c η hc hη
  have E := Filter.eventually_gt_atTop (0:ℝ)
  have l := Real.log_pos (x:=4) (by simp)
  apply ((Real.summable_nat_rpow.2 (neg_lt_neg one_lt_two)).mul_right _).of_norm_bounded_eventually_nat
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const l).eventually (E.and (Real.tendsto_log_atTop.eventually (E.and (((tendsto_rpow_atTop hη).const_mul_atTop hc).eventually_ge_atTop 2))))] with j ⟨hz,hy,hj⟩
  rw [Real.log_pow, Real.norm_eq_abs, Real.abs_exp, ← Real.mul_rpow j.cast_nonneg l.le, Real.rpow_def_of_pos hz, Real.exp_le_exp, Real.rpow_add hy, Real.rpow_one]
  nlinarith
