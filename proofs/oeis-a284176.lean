import OMAStatements.S_oeis_a284176

open OMA.S_oeis_a284176 PowerSeries

lemma coefficient_contradiction (a : ℕ → ℤ)
    (hr : a 17 = 100 * a (17 - 2) + a (17 - 8) - 100 * a (17 - 10))
    (hg : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) * (1 + X ^ 4)) =
      (1 + 100 * X ^ 4 + 100 * X ^ 6 + 10000 * X ^ 7 - 909901 * X ^ 8 + 100 * X ^ 10
       + 10000 * X ^ 11 - 910000 * X ^ 12 + 100000000 * X ^ 13 + 1000000000 * X ^ 14
       + 100000000 * X ^ 17 : PowerSeries ℤ)) : False := by
  let f := PowerSeries.mk a
  have hs :
      (1 : ℤ) • (f * X ^ 0) +
        (-100 : ℤ) • (f * X ^ 2) +
        (-1 : ℤ) • (f * X ^ 8) +
        (100 : ℤ) • (f * X ^ 10) =
      (1 : ℤ) • X ^ 0 +
        (100 : ℤ) • X ^ 4 +
        (100 : ℤ) • X ^ 6 +
        (10000 : ℤ) • X ^ 7 +
        (-909901 : ℤ) • X ^ 8 +
        (100 : ℤ) • X ^ 10 +
        (10000 : ℤ) • X ^ 11 +
        (-910000 : ℤ) • X ^ 12 +
        (100000000 : ℤ) • X ^ 13 +
        (1000000000 : ℤ) • X ^ 14 +
        (100000000 : ℤ) • X ^ 17 := by
    simp only [f, zsmul_eq_mul]
    linear_combination hg
  have hc := congrArg (PowerSeries.coeff 17) hs
  simp only [f, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  norm_num [zsmul_eq_mul] at hc hr
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a284176.main) := by
  intro h
  exact coefficient_contradiction a (h.2 17 (by decide)) h.1
