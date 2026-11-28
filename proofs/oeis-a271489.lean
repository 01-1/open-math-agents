import OMAStatements.S_oeis_a271489

/-!
# A271489: the conjectured package is inconsistent

Coefficient 10 of the generating-function identity reads
`a 10 - 2 a 7 - a 4 - a 1 = 1` (the numerator's `X ^ 10` coefficient), while the claimed
recurrence at `n = 10` says that the same combination is `0`. So the conjunction of the claims
is false, whatever the sequence is.
-/

open OMA.S_oeis_a271489 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a271489.main) := by
  rintro ⟨h, g⟩
  rw [show ∀ A : PowerSeries ℤ, A * (1 - 2 * X ^ 3 - X ^ 6 - X ^ 9) =
    A - C 2 * (A * X ^ 3) - A * X ^ 6 - A * X ^ 9 by intro; simp; ring,
    show (1 + 2 * X + 3 * X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 10 -
    X ^ 13 : PowerSeries ℤ) = 1 + C 2 * X ^ 1 + C 3 * X ^ 2 + C 2 * X ^ 3 + X ^ 4 + X ^ 5 +
    X ^ 6 + X ^ 7 + X ^ 8 + X ^ 10 - X ^ 13 by simp] at g
  have := congrArg (coeff 10) g
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C] at this
  simp [coeff_X_pow] at this
  linarith [h 10 (by norm_num)]
