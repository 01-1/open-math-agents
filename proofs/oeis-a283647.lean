import OMAStatements.S_oeis_a283647

open OMA.S_oeis_a283647 PowerSeries

lemma coefficient_contradiction (a : ℕ → ℤ)
    (hg : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 + X ^ 2) * (1 + X ^ 4)) =
      1 + 3 * X + X ^ 2 - X ^ 3 + X ^ 4 - X ^ 5 + 9 * X ^ 6 + 7 * X ^ 7 - 4 * X ^ 9 + 8 * X ^ 10 + 8 * X
      ^ 11 + 128 * X ^ 15)
    (hrule : ∀ n : ℕ, 11 < n → a n = 4 * a (n - 2) + a (n - 8) - 4 * a (n - 10)) : False := by
  let f := PowerSeries.mk a
  have hp : (1 : ℤ) • (f * X ^ 0)
      + (-4 : ℤ) • (f * X ^ 2)
      + (-1 : ℤ) • (f * X ^ 8)
      + (4 : ℤ) • (f * X ^ 10) =
      (1 : ℤ) • X ^ 0
      + (3 : ℤ) • X ^ 1
      + (1 : ℤ) • X ^ 2
      + (-1 : ℤ) • X ^ 3
      + (1 : ℤ) • X ^ 4
      + (-1 : ℤ) • X ^ 5
      + (9 : ℤ) • X ^ 6
      + (7 : ℤ) • X ^ 7
      + (-4 : ℤ) • X ^ 9
      + (8 : ℤ) • X ^ 10
      + (8 : ℤ) • X ^ 11
      + (128 : ℤ) • X ^ 15 := by
    convert hg using 1 <;> simp only [f, zsmul_eq_mul] <;> push_cast <;> ring
  have hc := congrArg (coeff 15) hp
  simp only [f, map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk] at hc
  norm_num [zsmul_eq_mul] at hc
  have hr := hrule 15 (by decide)
  norm_num only [Nat.reduceSub, Nat.reduceMod, Nat.cast_ofNat] at hr
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283647.main) := by
  intro h
  exact coefficient_contradiction a h.1 h.2
