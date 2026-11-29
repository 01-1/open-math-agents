import OMAStatements.S_oeis_a271004

open OMA.S_oeis_a271004 PowerSeries

lemma coefficient_contradiction (a : ℕ → ℤ)
    (hr : a 11 = 3 * a (11 - 2) - 3 * a (11 - 4) + a (11 - 6))
    (hg : PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X) ^ 3) =
      (1 + 8 * X + X ^ 2 + 20 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 - 3 * X ^ 6 - 4 * X ^ 7 - 3 * X ^ 8
       + 8 * X ^ 9 - 4 * X ^ 11 : PowerSeries ℤ)) : False := by
  let f := PowerSeries.mk a
  have hs :
      (1 : ℤ) • (f * X ^ 0) +
        (-3 : ℤ) • (f * X ^ 2) +
        (3 : ℤ) • (f * X ^ 4) +
        (-1 : ℤ) • (f * X ^ 6) =
      (1 : ℤ) • X ^ 0 +
        (8 : ℤ) • X ^ 1 +
        (1 : ℤ) • X ^ 2 +
        (20 : ℤ) • X ^ 3 +
        (4 : ℤ) • X ^ 4 +
        (4 : ℤ) • X ^ 5 +
        (-3 : ℤ) • X ^ 6 +
        (-4 : ℤ) • X ^ 7 +
        (-3 : ℤ) • X ^ 8 +
        (8 : ℤ) • X ^ 9 +
        (-4 : ℤ) • X ^ 11 := by
    simp only [f, zsmul_eq_mul]
    linear_combination hg
  have hc := congrArg (PowerSeries.coeff 11) hs
  simp only [f, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  norm_num [zsmul_eq_mul] at hc hr
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a271004.main) := by
  intro h
  exact coefficient_contradiction a (h.2.2.2.1 11 (by decide)) h.2.2.2.2
