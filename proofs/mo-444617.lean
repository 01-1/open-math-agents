import OMAStatements.S_mo_444617

namespace OMA.X_mo_444617

open Polynomial

theorem coeff_g (n : ℕ) : (X + X ^ 2 : ℂ[X]).coeff n =
    if n = 1 then 1 else if n = 2 then 1 else 0 := by
  rw [coeff_add, coeff_X, coeff_X_pow]
  rcases Nat.lt_trichotomy n 1 with h | h | h
  · have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    simp [h1, h2, Ne.symm h1]
  · subst h; simp
  · have h1 : n ≠ 1 := by omega
    by_cases h2 : n = 2
    · subst h2; simp
    · simp [h1, h2, Ne.symm h1]

theorem coeff_f (n : ℕ) : (X ^ 2 : ℂ[X]).coeff n = if n = 2 then 1 else 0 := by
  rw [coeff_X_pow]

theorem comp_eq : (X ^ 2 : ℂ[X]).comp (X + X ^ 2) = X ^ 2 + C 2 * X ^ 3 + X ^ 4 := by
  have h : (C (2 : ℂ)) = (2 : ℂ[X]) := map_ofNat C 2
  rw [pow_comp, X_comp, h]; ring

theorem coeff_fg (n : ℕ) : (X ^ 2 + C 2 * X ^ 3 + X ^ 4 : ℂ[X]).coeff n =
    if n = 2 then 1 else if n = 3 then 2 else if n = 4 then 1 else 0 := by
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_X_pow]
  by_cases h2 : n = 2
  · subst h2; simp
  · by_cases h3 : n = 3
    · subst h3; simp
    · by_cases h4 : n = 4
      · subst h4; simp
      · simp [h2, h3, h4]

end OMA.X_mo_444617

open Polynomial OMA.X_mo_444617 in
theorem OMA.solution : type_of% @OMA.S_mo_444617.main := by
  refine ⟨X ^ 2, X + X ^ 2, by simp, by simp, ?_, ?_, ?_⟩
  · intro p hp n hn
    rcases hp with rfl | rfl
    · rw [coeff_f] at hn ⊢
      split_ifs at hn ⊢ <;> simp_all
    · rw [coeff_g] at hn ⊢
      split_ifs at hn ⊢ <;> simp_all
  · refine ⟨1, 3, 2, ?_, ?_, ?_, by norm_num⟩
    · constructor
      · exact ⟨1, by rw [coeff_g]; simp, by rw [coeff_g]; simp⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [coeff_g] at hn ⊢
        split_ifs at hn ⊢ <;> simp_all
    · constructor
      · exact ⟨2, by rw [coeff_f]; simp, by rw [coeff_f]; norm_num⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [coeff_f] at hn ⊢
        split_ifs at hn ⊢ with h <;> simp_all <;> norm_num
    · rw [comp_eq]
      constructor
      · exact ⟨3, by rw [coeff_fg]; simp, by rw [coeff_fg]; norm_num⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [coeff_fg] at hn ⊢
        split_ifs at hn ⊢ <;> simp_all
  · refine ⟨0, 0, Real.log 2, ?_, ?_, ?_, ?_⟩
    · constructor
      · exact ⟨1, by rw [coeff_g]; simp, by rw [coeff_g]; simp⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [coeff_g] at hn ⊢
        split_ifs at hn ⊢ <;> simp_all
    · constructor
      · exact ⟨2, by rw [coeff_f]; simp, by rw [coeff_f]; simp⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [coeff_f] at hn ⊢
        split_ifs at hn ⊢ with h <;> simp_all
    · rw [comp_eq]
      constructor
      · exact ⟨3, by rw [coeff_fg]; simp, by rw [coeff_fg]; simp⟩
      · rintro a ⟨n, hn, rfl⟩
        rw [coeff_fg] at hn ⊢
        split_ifs at hn ⊢ <;> simp_all <;> positivity
    · have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      exact ne_of_lt this
