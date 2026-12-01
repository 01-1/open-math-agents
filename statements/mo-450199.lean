import Mathlib

/-! # Confusion about proof of C⁰ bounds for Floer curves on cotangent bundles
https://mathoverflow.net/questions/450199
-/
namespace OMA.S_mo_450199

noncomputable def v (μ ν a b s _t : ℝ) : ℝ :=
  let δ := (b-a)/2
  1/2 * μ * (1+ν) * (δ^2 - (s-a-δ)^2) + ν

noncomputable def op (μ : ℝ) (f : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  -(deriv (deriv (fun x => f x t)) s + deriv (deriv (f s)) t) - μ * f s t

/-- The sign computation for the barrier in the question. -/
theorem main : ∀ (μ ν a b s t : ℝ), 0 < μ → 0 ≤ ν → a < b → s ∈ Set.Icc a b →
  op μ (v μ ν a b) s t = μ - 1/2 * μ^2 * (1+ν) * (s-a)*(b-s) ∧
  op μ (v μ ν a b) s t ≤ μ ∧ (a < s → s < b → op μ (v μ ν a b) s t < μ) := by sorry
end OMA.S_mo_450199
