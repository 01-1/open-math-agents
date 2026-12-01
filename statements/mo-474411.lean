import Mathlib
/-! # Existence of unique-up-to-shift solution of a Volterra equation
https://mathoverflow.net/questions/474411 -/
namespace OMA.S_mo_474411
open Set
def D := Ioc (0:ℝ) 1
def Delta := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}
def Sol (k : ℝ → ℝ → ℝ) (f x : ℝ → ℝ) : Prop := ContinuousOn x D ∧ (∃ M : ℝ, ∀ t ∈ D, |x t| ≤ M) ∧ ∀ t ∈ D, x t + (∫ s in 0..t, k t s * x s) = f t
theorem main : ∀ (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ), ContinuousOn (fun p : ℝ × ℝ => k p.1 p.2) Delta → ContinuousOn f D → (∀ t ∈ D, ∃ M : ℝ, ∀ s ∈ Ioc 0 t, |k t s| ≤ M) → (∀ t ∈ D, (∫ s in 0..t, k t s) = -1) → ∃ x, Sol k f x ∧ ∀ y, Sol k f y → ∃ c : ℝ, ∀ t ∈ D, y t = x t + c := by sorry
end OMA.S_mo_474411
