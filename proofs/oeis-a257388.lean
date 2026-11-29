import OMAStatements.S_oeis_a257388

/-!
A257388: `a 0 = 1`, `a 1 = 4`, `a (n + 2) = 4 ^ (n + 2) + ∑ k : Fin (n + 1), a k * a (n - k)`.
Let `A = ∑ a n X ^ n ∈ ℤ⟦X⟧`.
1. Coefficient-by-coefficient, `A - A ^ 2 * X ^ 2 = ∑ 4 ^ n X ^ n`, so
   `(1 - 4 * X) * (A - A ^ 2 * X ^ 2) = 1`.
2. Differentiating and taking a polynomial combination eliminates `A ^ 2` and `A * A'` directly,
   giving `X * (1 - 8 * X + 12 * X ^ 2 + 16 * X ^ 3) * A' + (2 - 16 * X + 28 * X ^ 2 + 24 * X ^ 3) * A = 2 - 4 * X`.
3. Taking the coefficient of `X ^ n` for `n ≥ 3` yields Mathar's recurrence.
-/

open PowerSeries OMA.S_oeis_a257388

theorem OMA.solution : type_of% @OMA.S_oeis_a257388.main := by
  let A : ℤ⟦X⟧ := mk a
  have hA : ∀ m, coeff m A = a m := fun m => coeff_mk m a
  have hB : A - A ^ 2 * X ^ 2 = mk (4 ^ ·) := by
    ext m
    rcases m with _ | _ | k
    · simp [A, a]
    · simp [A, a, coeff_mul_X_pow']
    · rw [map_sub, coeff_mk, coeff_mk, show k + 1 + 1 = k + 2 from rfl, coeff_mul_X_pow,
        sq, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A),
        ← Fin.sum_univ_eq_sum_range]
      simp [hA, a]
  have h0 : (1 - C 4 * X) * (A - A ^ 2 * X ^ 2) = 1 := by
    rw [hB]
    ext m
    rcases m with _ | k
    · simp [sub_mul, mul_assoc]
    · simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_mk,
        coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ']
      ring
  have h1 := congrArg (d⁄dX ℤ) h0
  simp only [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, derivative_C, derivative_X,
    derivative_pow, smul_eq_mul, mul_one, mul_zero, add_zero, Nat.cast_ofNat] at h1
  let D := X * d⁄dX ℤ A
  have key : (D + C 2 * A) + X * (C (-8) * D + C (-16) * A) +
      X ^ 2 * (C 12 * D + C 28 * A) + X ^ 3 * (C 16 * D + C 24 * A) = C 2 - C 4 * X := by
    simp only [D, map_neg, map_ofNat] at h0 h1 ⊢
    linear_combination X * (1 - 4 * X) * (1 - 2 * X ^ 2 * A) * h1 +
      (4 * X ^ 3 * (1 - 4 * X) * d⁄dX ℤ A + 4 * X ^ 2 * (1 - 6 * X) * A + 2 - 4 * X) * h0
  have hD : ∀ m, coeff m D = a m * m := by
    intro m
    rcases m with _ | k
    · simp [D]
    · simp [D, A, coeff_derivative]
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hc := congrArg (coeff (k + 3)) key
  simp only [map_add, map_sub, coeff_succ_X_mul, coeff_X_pow_mul', coeff_C_mul, coeff_C, coeff_X,
    hD, hA] at hc
  simp only [show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega, ↓reduceIte,
    show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega, show k + 3 - 1 = k + 2 by omega,
    show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega, mul_zero, sub_self] at hc ⊢
  push_cast at hc ⊢
  linarith
