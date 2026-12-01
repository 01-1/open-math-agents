import OMAStatements.S_oeis_a101348

open PowerSeries OMA.S_oeis_a101348

namespace OMA.X_oeis_a101348

theorem rec_a (m : ℕ) : a (m + 16) = a (m + 15) + a (m + 13) - a (m + 12) - 2 * a (m + 10) + 2 * a (m + 9) + 2 * a (m + 7) - 2 * a (m + 6) - a (m + 4) + a (m + 3) + a (m + 1) - a (m + 0) := by
  rw [a]

end OMA.X_oeis_a101348

open OMA.X_oeis_a101348 in
theorem OMA.solution : type_of% @OMA.S_oeis_a101348.main := by
  set c := PowerSeries.mk a with hc
  rw [show PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X ^ 2) ^ 2 * (1 + X + X ^ 2) * (1 - X ^ 2 + X ^ 4) ^ 2) = c - (c * X ^ 1) - (c * X ^ 3) + (c * X ^ 4) + C 2 * (c * X ^ 6) - C 2 * (c * X ^ 7) - C 2 * (c * X ^ 9) + C 2 * (c * X ^ 10) + (c * X ^ 12) - (c * X ^ 13) - (c * X ^ 15) + (c * X ^ 16) from by simp only [map_ofNat]; ring]
  rw [show (X * (1 + X ^ 2 - X ^ 3 - 2 * X ^ 4 + 2 * X ^ 5 - X ^ 6 + 2 * X ^ 7 - X ^ 8 + X ^ 9) : PowerSeries ℤ) = X ^ 1 + X ^ 3 - X ^ 4 - C 2 * X ^ 5 + C 2 * X ^ 6 - X ^ 7 + C 2 * X ^ 8 - X ^ 9 + X ^ 10 from by simp only [map_ofNat]; ring]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_mul_X_pow', coeff_C_mul, hc, coeff_mk,
    coeff_C_mul_X_pow, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 16 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    simp only [show m + 16 - 1 = m + 15 from by omega, show m + 16 - 3 = m + 13 from by omega, show m + 16 - 4 = m + 12 from by omega, show m + 16 - 6 = m + 10 from by omega, show m + 16 - 7 = m + 9 from by omega, show m + 16 - 9 = m + 7 from by omega, show m + 16 - 10 = m + 6 from by omega, show m + 16 - 12 = m + 4 from by omega, show m + 16 - 13 = m + 3 from by omega, show m + 16 - 15 = m + 1 from by omega, show m + 16 - 16 = m + 0 from by omega]
    rw [rec_a m]
    ring
