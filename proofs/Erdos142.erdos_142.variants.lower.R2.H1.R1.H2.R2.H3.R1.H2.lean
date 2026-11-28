import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1

open Real Filter in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1.H2 := by
  intro c η hc hη
  have L := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have T := (tendsto_rpow_atTop hη).comp L
  refine Summable.of_norm_bounded_eventually_nat (summable_nat_pow_inv.2 one_lt_two) ?_
  filter_upwards [eventually_gt_atTop 1, L.eventually_gt_atTop 0,
    L.eventually_ge_atTop (-2 * log (log 2)),
    T.eventually_ge_atTop (2 * (2 : ℝ) ^ (1 + η) / c)] with m hm1 z zd hp
  dsimp at z zd
  have hm : (0 : ℝ) < m := by exact_mod_cast zero_lt_one.trans hm1
  have h2 : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hyeq : log (log ((2 : ℝ) ^ m)) = log (m : ℝ) + log (log 2) := by
    rw [log_pow, log_mul hm.ne' h2.ne']
  have hyge : log (m : ℝ) / 2 ≤ log (log ((2 : ℝ) ^ m)) := by
    rw [hyeq]
    linarith
  have hrpow : (log (m : ℝ) / 2) ^ (1 + η) ≤ log (log ((2 : ℝ) ^ m)) ^ (1 + η) :=
    rpow_le_rpow (half_pos z).le hyge (by positivity)
  have hd : (log (m : ℝ) / 2) ^ (1 + η) =
      (log (m : ℝ)) ^ (1 + η) / (2 : ℝ) ^ (1 + η) := div_rpow z.le zero_le_two _
  have zpow : (log (m : ℝ)) ^ (1 + η) = log (m : ℝ) * (log (m : ℝ)) ^ η := by
    rw [rpow_add z, rpow_one]
  have hkey : 2 * log (m : ℝ) ≤ c * log (log ((2 : ℝ) ^ m)) ^ (1 + η) := by
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ c * log (m : ℝ) / (2 : ℝ) ^ (1 + η) by positivity)
    calc 2 * log (m : ℝ) = c * log (m : ℝ) / (2 : ℝ) ^ (1 + η) * (2 * (2 : ℝ) ^ (1 + η) / c) := by
          field_simp [hc.ne']
      _ ≤ c * log (m : ℝ) / (2 : ℝ) ^ (1 + η) * (log (m : ℝ)) ^ η := hp'
      _ = c * (log (m : ℝ) / 2) ^ (1 + η) := by rw [hd, zpow]; ring
      _ ≤ c * log (log ((2 : ℝ) ^ m)) ^ (1 + η) := mul_le_mul_of_nonneg_left hrpow hc.le
  rw [norm_of_nonneg (exp_pos _).le, ← exp_log (pow_pos hm 2), ← exp_neg, log_pow (m : ℝ) 2]
  refine exp_le_exp.2 ?_
  push_cast
  nlinarith
