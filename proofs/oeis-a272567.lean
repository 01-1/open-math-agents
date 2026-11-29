import OMAStatements.S_oeis_a272567

open OMA.S_oeis_a272567 PowerSeries

lemma coefficient_contradiction (a : ℕ → ℤ)
    (hr : a 6 = (-a (6 - 1)) + 2 * a (6 - 2) + 2 * a (6 - 3) - a (6 - 4) - a (6 - 5))
    (hg : PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X) ^ 3) =
      (7 + 4 * X + 22 * X ^ 2 + 3 * X ^ 4 - 4 * X ^ 6 - 4 * X ^ 7 + 8 * X ^ 8 - 4 * X ^ 10 : PowerSeries ℤ)) : False := by
  let f := PowerSeries.mk a
  have hs :
      (1 : ℤ) • (f * X ^ 0) +
        (1 : ℤ) • (f * X ^ 1) +
        (-2 : ℤ) • (f * X ^ 2) +
        (-2 : ℤ) • (f * X ^ 3) +
        (1 : ℤ) • (f * X ^ 4) +
        (1 : ℤ) • (f * X ^ 5) =
      (7 : ℤ) • X ^ 0 +
        (4 : ℤ) • X ^ 1 +
        (22 : ℤ) • X ^ 2 +
        (3 : ℤ) • X ^ 4 +
        (-4 : ℤ) • X ^ 6 +
        (-4 : ℤ) • X ^ 7 +
        (8 : ℤ) • X ^ 8 +
        (-4 : ℤ) • X ^ 10 := by
    simp only [f, zsmul_eq_mul]
    linear_combination hg
  have hc := congrArg (PowerSeries.coeff 6) hs
  simp only [f, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  norm_num [zsmul_eq_mul] at hc hr
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272567.main) := by
  intro h
  exact coefficient_contradiction a (h.2.2.2.1 6 (by decide)) h.2.2.2.2
