import OMAStatements.S_oeis_a288762
import Mathlib

/-!
# OEIS A288762: Barker's conjectures for the diagonal (corner to origin, base 2) of Rule 501: the conjectured package is inconsistent

The denominator expands to `(1) X^0 + (-5) X^2 + (4) X^4`, the denominator of the claimed recurrence. So the coefficient
of `X ^ 6` in the generating-function identity says that the recurrence combination at `n = 6`
equals `-8`, while the claimed recurrence at `n = 6` says that it is `0`. So the conjunction of
the claims is false.
-/

open OMA.S_oeis_a288762 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288762.main) := by
  rintro ⟨h, -, -, hX⟩
  generalize a = f at h hX
  have := congrArg (coeff 6) h
  rw [show ∀ S : ℤ⟦X⟧, S * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      S + X ^ 2 * S * C (-5) + X ^ 4 * S * C 4 from fun S => by simp; ring] at this
  simp only [← map_ofNat (C (R := ℤ)), map_add, map_sub, coeff_mul_C, coeff_X_pow_mul',
    coeff_X_pow, coeff_mk, coeff_C_mul, coeff_X, coeff_one] at this
  have := hX 6 (by norm_num)
  norm_num at *
  omega
