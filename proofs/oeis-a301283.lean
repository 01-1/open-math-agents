import OMAStatements.S_oeis_a301283
import Mathlib

/-!
# A301283: the conjectured package is inconsistent

The denominator of the generating function, `(1-X)^2 (1+X^2)^2 (1+X+X^2)`, expands to
`1 - X + 2X^2 - 3X^3 + 2X^4 - 3X^5 + 2X^6 - X^7 + X^8`, which is the characteristic polynomial of
the claimed recurrence.  So the coefficient of `X ^ 10` of the generating-function identity says
that `a 10 - a 9 + 2 a 8 - 3 a 7 + 2 a 6 - 3 a 5 + 2 a 4 - a 3 + a 2 = -1`, while the recurrence at
`n = 10` says that the same expression is `0`.  No value of the sequence has to be computed.
-/

open OMA.S_oeis_a301283 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301283.main) := by
  rintro ⟨h, r, -⟩
  have h := congrArg (coeff 10) h
  simp [show (1-X)^2*(1+X^2)^2*(1+X+X^2) = (1 - X^1 + 2*X^2 - 3*X^3 + 2*X^4 - 3*X^5 + 2*X^6 - X^7
    + X^8 : ℤ⟦X⟧) by ring, mul_add, mul_sub, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
    ← map_ofNat (C : ℤ →+* _), -eq_intCast] at h
  linarith [r 10 (by norm_num)]
