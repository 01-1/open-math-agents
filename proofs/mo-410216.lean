import OMAStatements.S_mo_410216

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  change IsCoprime ((X : ℚ[X]) ^ 2 - 2) (2 * X) ∧ _ ∧ _ ∧ _
  refine ⟨?_, by ring, ?_, ?_⟩
  · refine ⟨C (-1/2 : ℚ), C (1/4 : ℚ) * X, ?_⟩
    have hc : C (-1/2 : ℚ) + 2 * C (1/4 : ℚ) = (0 : ℚ[X]) := by
      rw [← map_ofNat C 2, ← map_mul, ← map_add]
      norm_num
    have hd : -(C (-1/2 : ℚ) * 2) = (1 : ℚ[X]) := by
      rw [← map_ofNat C 2, ← map_mul, ← map_neg]
      norm_num
    linear_combination X ^ 2 * hc + hd
  · intro hu
    have h := coeff_eq_zero_of_natDegree_lt (p := (X : ℚ[X])^2 - 2*X + 2)
      (n := 2) (by rw [natDegree_eq_zero_of_isUnit hu]; decide)
    norm_num [coeff_add, coeff_sub, coeff_X_pow, show (2 : ℚ[X]) = C (2 : ℚ) by exact (map_ofNat C 2).symm,
      coeff_C_mul, coeff_X] at h
  · intro hu
    have h := coeff_eq_zero_of_natDegree_lt (p := (X : ℚ[X])^2 + 2*X + 2)
      (n := 2) (by rw [natDegree_eq_zero_of_isUnit hu]; decide)
    norm_num [coeff_add, coeff_X_pow, show (2 : ℚ[X]) = C (2 : ℚ) by exact (map_ofNat C 2).symm,
      coeff_C_mul, coeff_X] at h
