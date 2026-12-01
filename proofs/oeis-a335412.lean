import OMAStatements.S_oeis_a335412

open PowerSeries OMA.S_oeis_a335412

namespace OMA.X_oeis_a335412

theorem rec_a (m : ℕ) : a (m + 14) = a (m + 13) + a (m + 12) - a (m + 11) + a (m + 4) - a (m + 3) - a (m + 2) + a (m + 1) := by
  rw [a]

end OMA.X_oeis_a335412

open OMA.X_oeis_a335412 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335412.main := by
  set c := PowerSeries.mk a with hc
  rw [show PowerSeries.mk a * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) = c - (c * X ^ 1) - (c * X ^ 2) + (c * X ^ 3) - (c * X ^ 10) + (c * X ^ 11) + (c * X ^ 12) - (c * X ^ 13) from by (try simp only [map_ofNat]); ring]
  rw [show (3 * X * (1 + 3 * X + 8 * X ^ 2 + 2 * X ^ 3 + 14 * X ^ 4 + 2 * X ^ 5 + 14 * X ^ 6 + 2 * X ^ 7 + 14 * X ^ 8 - 10 * X ^ 9 + 25 * X ^ 10 + 11 * X ^ 11 - 6 * X ^ 12) : PowerSeries ℤ) = C 3 * X ^ 1 + C 9 * X ^ 2 + C 24 * X ^ 3 + C 6 * X ^ 4 + C 42 * X ^ 5 + C 6 * X ^ 6 + C 42 * X ^ 7 + C 6 * X ^ 8 + C 42 * X ^ 9 - C 30 * X ^ 10 + C 75 * X ^ 11 + C 33 * X ^ 12 - C 18 * X ^ 13 from by (try simp only [map_ofNat]); ring]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_mul_X_pow', coeff_C_mul, hc, coeff_mk,
    coeff_C_mul_X_pow, coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge n 14 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    simp only [show m + 14 - 1 = m + 13 from by omega, show m + 14 - 2 = m + 12 from by omega, show m + 14 - 3 = m + 11 from by omega, show m + 14 - 10 = m + 4 from by omega, show m + 14 - 11 = m + 3 from by omega, show m + 14 - 12 = m + 2 from by omega, show m + 14 - 13 = m + 1 from by omega]
    rw [rec_a m]
    ring
