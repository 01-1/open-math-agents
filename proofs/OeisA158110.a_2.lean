import FormalConjectures.OEIS.«158110»

/-! Only powers up to two of the inner series can contribute to the coefficient of X². -/

open PowerSeries OeisA158110 Finset

theorem OMA.solution : type_of% @OeisA158110.a_2 := by
  rw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := range 3)]
  · norm_num [sum_range_succ, pow_succ, coeff_mul, Nat.sum_antidiagonal_succ, logSeries]
  · intro d
    contrapose!
    intro hd
    simp at hd
    simp [coeff_of_lt_order _ ((ENat.natCast_lt_natCast.mpr (by omega : 2 < d)).trans_le
      (le_order_pow_of_constantCoeff_eq_zero (φ := logSeries 2 3) d rfl))]
