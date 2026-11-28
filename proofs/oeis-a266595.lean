import OMAStatements.S_oeis_a266595

/-!
# A266595: the conjectured package is inconsistent

The denominator `(1 - X) ^ 2 (1 + X) ^ 2` is `1 - 2 X ^ 2 + X ^ 4`, so coefficient 5 of the
generating-function identity reads `a 5 - 2 a 3 + a 1 = -3`, while the claimed recurrence at
`n = 5` says that the same combination is `0`. So the conjunction of the claims is false,
whatever the sequence is.
-/

open OMA.S_oeis_a266595 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a266595.main) := by
  rintro ⟨-, h, g⟩
  rw [show ∀ A : PowerSeries ℤ, A * ((1 - X) ^ 2 * (1 + X) ^ 2) =
    A - C 2 * (A * X ^ 2) + A * X ^ 4 by intro; simp; ring,
    show (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : PowerSeries ℤ) =
    C 2 * X ^ 1 + C 2 * X ^ 2 + X ^ 3 + C 2 * X ^ 4 - C 3 * X ^ 5 by simp; ring] at g
  have := congrArg (coeff 5) g
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C] at this
  simp [coeff_X_pow] at this
  linarith [h 5 (by norm_num)]
