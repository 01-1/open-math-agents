import OMAStatements.S_mse_622434
import Mathlib

open OMA.S_mse_622434

theorem OMA.solution : type_of% @OMA.S_mse_622434.main := by
  intro a h
  obtain ⟨ha, _, _, ⟨d, hd⟩, _⟩ := h
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hdR : (d : ℝ)^2 = (a : ℝ)^2 + (a : ℝ)^2 := by exact_mod_cast hd
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hdpos : 0 ≤ (d : ℝ) := by positivity
  have heq : (d : ℝ) = (a : ℝ) * Real.sqrt 2 := by
    apply (sq_eq_sq₀ hdpos (mul_nonneg haR.le hspos)).mp
    rw [mul_pow, hs]
    linarith
  apply irrational_sqrt_two
  refine ⟨(d : ℚ) / a, ?_⟩
  push_cast
  apply (div_eq_iff (ne_of_gt haR)).2
  linarith