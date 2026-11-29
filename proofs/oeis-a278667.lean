import OMAStatements.S_oeis_a278667

open OMA.S_oeis_a278667 PowerSeries

lemma coefficient_contradiction (a : ℕ → ℤ)
    (hr : a 10 = 2 * a (10 - 1) + a (10 - 4) - 2 * a (10 - 5))
    (hg : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + X ^ 2)) =
      (1 + X - 3 * X ^ 2 - 3 * X ^ 3 - 4 * X ^ 4 + 12 * X ^ 5 + 16 * X ^ 6 - 64 * X ^ 7
       + 64 * X ^ 10 : PowerSeries ℤ)) : False := by
  let f := PowerSeries.mk a
  have hs :
      (1 : ℤ) • (f * X ^ 0) +
        (-2 : ℤ) • (f * X ^ 1) +
        (-1 : ℤ) • (f * X ^ 4) +
        (2 : ℤ) • (f * X ^ 5) =
      (1 : ℤ) • X ^ 0 +
        (1 : ℤ) • X ^ 1 +
        (-3 : ℤ) • X ^ 2 +
        (-3 : ℤ) • X ^ 3 +
        (-4 : ℤ) • X ^ 4 +
        (12 : ℤ) • X ^ 5 +
        (16 : ℤ) • X ^ 6 +
        (-64 : ℤ) • X ^ 7 +
        (64 : ℤ) • X ^ 10 := by
    simp only [f, zsmul_eq_mul]
    linear_combination hg
  have hc := congrArg (PowerSeries.coeff 10) hs
  simp only [f, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  norm_num [zsmul_eq_mul] at hc hr
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a278667.main) := by
  intro h
  exact coefficient_contradiction a (h.1 10 (by decide)) h.2
