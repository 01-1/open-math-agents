import OMAStatements.S_mo_374935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374935.main := by
  constructor
  · rw [Complex.log_neg_one, norm_mul]
    simp [abs_of_nonneg Real.pi_nonneg]
  · rw [Complex.log_I, norm_mul]
    simp [abs_of_nonneg Real.pi_nonneg]
