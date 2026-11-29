import OMAStatements.S_oeis_a267876

/-!
# A267876: the conjectured package is inconsistent

The denominator `(1 - X) (1 - 100 X)` is `1 - 101 X + 100 X ^ 2`, so coefficient 5 of the
generating-function identity reads `a 5 - 101 a 4 + 100 a 3 = -100000`, while the claimed
recurrence at `n = 5` says that the same combination is `0`. So the conjunction of the claims is
false, whatever the sequence is.
-/

open OMA.S_oeis_a267876 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267876.main) := by
  rintro ⟨h, g⟩
  rw [show ∀ A : PowerSeries ℤ, A * ((1 - X) * (1 - 100 * X)) =
    A - C 101 * (A * X ^ 1) + C 100 * (A * X ^ 2) by intro; simp; ring,
    show (1 - 101 * X + 10201 * X ^ 2 + 89910 * X ^ 3 - 100000 * X ^ 5 : PowerSeries ℤ) =
    1 - C 101 * X ^ 1 + C 10201 * X ^ 2 + C 89910 * X ^ 3 - C 100000 * X ^ 5 by simp] at g
  have := congrArg (coeff 5) g
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C] at this
  simp at this
  linarith [h 5 (by norm_num)]
