import OMAStatements.S_mo_322988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322988.main := by
  intro Ω m μ p X hX σ a b c h
  have h₁ := h 1 0 1
  have h₂ := h 0 1 2
  change ProbabilityTheory.covariance (X 1) (X 2) μ = a at h₁
  change ProbabilityTheory.covariance (X 1) (X 2) μ = c at h₂
  exact h₁.symm.trans h₂
