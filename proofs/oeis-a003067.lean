import OMAStatements.S_oeis_a003067

-- Same idea as the first proof (credit @ShoQo): compare the coefficient of X^20, which needs
-- a(19) = 79, a(20) = 84 and a(21) = 90. Here the kernel evaluates those three values directly
-- (decide +kernel) instead of twenty-one step lemmas.

open OMA.S_oeis_a003067 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a003067.main := fun h => by
  have hc := congrArg (coeff 20) h
  rw [show ∀ f : ℚ⟦X⟧, f * (X - 1) ^ 2 = f * X ^ 2 - f * X ^ 1 - f * X ^ 1 + f from fun f => by ring, ← map_ofNat C 2] at hc
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_C] at hc
  norm_num [a, (by decide +kernel : (st 18).1 = 79), (by decide +kernel : (st 19).1 = 84), (by decide +kernel : (st 20).1 = 90)] at hc
