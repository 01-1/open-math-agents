import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3

/-! Apply Cauchy condensation and compare its series with the shifted p-series. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R3.H2 := by
  intro f nonneg decreasing bound
  rw [← summable_condensed_iff_of_nonneg nonneg (fun _ _ _ h => decreasing h)]
  have series : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  exact series.of_norm_bounded_eventually_nat (bound.mono fun n h => by
    rwa [Real.norm_of_nonneg (mul_nonneg (by positivity) (nonneg _))])
