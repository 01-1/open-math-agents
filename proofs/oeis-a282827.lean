import OMAStatements.S_oeis_a282827

open OMA.S_oeis_a282827 PowerSeries

lemma coefficient_contradiction (a : ℕ → ℤ)
    (hr : a 17 = 100 * a (17 - 2) + a (17 - 8) - 100 * a (17 - 10))
    (hg : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 + X ^ 2) * (1 + X ^ 4)) =
      (1 + 1100 * X ^ 4 + 111000 * X ^ 5 - 99900 * X ^ 6 - 11100000 * X ^ 7 + 101099 * X ^ 8
       + 11111000 * X ^ 9 - 10099900 * X ^ 10 - 1111100000 * X ^ 11 + 910100000 * X ^ 12
       + 110101000000 * X ^ 13 - 1100000000 * X ^ 14 + 10000000 * X ^ 15 - 1000000000000 * X ^ 17 : PowerSeries ℤ)) : False := by
  let f := PowerSeries.mk a
  have hs :
      (1 : ℤ) • (f * X ^ 0) +
        (-100 : ℤ) • (f * X ^ 2) +
        (-1 : ℤ) • (f * X ^ 8) +
        (100 : ℤ) • (f * X ^ 10) =
      (1 : ℤ) • X ^ 0 +
        (1100 : ℤ) • X ^ 4 +
        (111000 : ℤ) • X ^ 5 +
        (-99900 : ℤ) • X ^ 6 +
        (-11100000 : ℤ) • X ^ 7 +
        (101099 : ℤ) • X ^ 8 +
        (11111000 : ℤ) • X ^ 9 +
        (-10099900 : ℤ) • X ^ 10 +
        (-1111100000 : ℤ) • X ^ 11 +
        (910100000 : ℤ) • X ^ 12 +
        (110101000000 : ℤ) • X ^ 13 +
        (-1100000000 : ℤ) • X ^ 14 +
        (10000000 : ℤ) • X ^ 15 +
        (-1000000000000 : ℤ) • X ^ 17 := by
    simp only [f, zsmul_eq_mul]
    linear_combination hg
  have hc := congrArg (PowerSeries.coeff 17) hs
  simp only [f, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  norm_num [zsmul_eq_mul] at hc hr
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282827.main) := by
  intro h
  exact coefficient_contradiction a (h.1 17 (by decide)) h.2
