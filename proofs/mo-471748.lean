import OMAStatements.S_mo_471748
import Mathlib
open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471748.main) := by
  intro h
  let P : ℤ[X] := X - C 2
  have hd : P.natDegree = 1 := natDegree_X_sub_C _
  have he (b : ℂ) : aeval b P = b - 2 := by
    simp only [P, map_sub, aeval_X, aeval_C]; norm_num
  have hh : IsGreatest {t : ℝ | ∃ k ≤ P.natDegree, t = |(P.coeff k : ℝ)|} 2 := by
    constructor
    · refine ⟨0, Nat.zero_le _, ?_⟩
      norm_num [P, coeff_sub, coeff_X, coeff_C]
    · rintro t ⟨k,hk,rfl⟩
      rw [hd] at hk
      interval_cases k <;> norm_num [P, coeff_sub, coeff_X, coeff_C]
  have hr : IsGreatest {t : ℝ | ∃ b : ℂ, aeval b P = 0 ∧ t = ‖b‖} 2 := by
    constructor
    · refine ⟨2, by rw [he, sub_self], by norm_num⟩
    · rintro t ⟨b,hb,rfl⟩
      rw [he, sub_eq_zero] at hb
      rw [hb]; norm_num
  have hi : ∀ u : ℤ, (1 : ℤ) ∣ u ↔ IsIntegral ℤ ((u : ℂ) * 2) := by
    intro u
    constructor
    · intro _
      exact (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := u)).mul (by exact_mod_cast (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 2)))
    · intro _; exact one_dvd _
  have hl : 0 < P.leadingCoeff := by rw [show P.leadingCoeff = 1 from leadingCoeff_X_sub_C _]; decide
  have hc := h 2 P 2 2 1 (monic_X_sub_C (2 : ℤ)).isPrimitive (irreducible_X_sub_C _) hl (by rw [he, sub_self]) hh hr (by decide) hi
  rw [hd] at hc
  norm_num at hc
