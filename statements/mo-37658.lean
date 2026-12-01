import Mathlib
/-! # Inverse Laplace transform of δ₁
https://mathoverflow.net/questions/37658

Ordinary integral inversion, tested on continuous compactly supported signals. -/
namespace OMA.S_mo_37658
open MeasureTheory Set
noncomputable def lap (f : ℝ → ℝ) (p : ℝ) : ℝ := ∫ y in Ioi (0:ℝ), f y * Real.exp (-p*y)
theorem main : ∃ ψ : ℝ → ℂ, ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → ∀ x : ℝ, 0 < x → IntegrableOn (fun p => (lap f p : ℂ) * ψ (p*x)) (Ioi 0) ∧ (∫ p in Ioi (0:ℝ), (lap f p : ℂ) * ψ (p*x)) = (f x : ℂ) := by sorry
end OMA.S_mo_37658
