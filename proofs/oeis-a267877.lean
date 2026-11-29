import OMAStatements.S_oeis_a267877

/-!
# A267877: the conjectured package is inconsistent

The denominator `(1 - X) (1 - 4 X)` is `1 - 5 X + 4 X ^ 2`, so coefficient 5 of the
generating-function identity reads `a 5 - 5 a 4 + 4 a 3 = -32`, while the claimed recurrence at
`n = 5` says that the same combination is `0`. So the conjunction of the claims is false,
whatever the sequence is.
-/

open OMA.S_oeis_a267877 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267877.main) := by
  rintro ⟨h, g⟩
  rw [show ∀ A : PowerSeries ℤ, A * ((1 - X) * (1 - 4 * X)) =
    A - C 5 * (A * X ^ 1) + C 4 * (A * X ^ 2) by intro; simp; ring,
    show (1 - 5 * X + 25 * X ^ 2 + 14 * X ^ 3 - 32 * X ^ 5 : PowerSeries ℤ) =
    1 - C 5 * X ^ 1 + C 25 * X ^ 2 + C 14 * X ^ 3 - C 32 * X ^ 5 by simp] at g
  have := congrArg (coeff 5) g
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C] at this
  simp at this
  linarith [h 5 (by norm_num)]
