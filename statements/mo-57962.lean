import Mathlib
/-! # Matrix normalization for constant row and column sums
https://mathoverflow.net/questions/57962 -/
namespace OMA.S_mo_57962
theorem main : ∀ (m n : ℕ) [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ), (∀ i j, 0 < A i j) → ∃ (r : Fin m → ℝ) (c : Fin n → ℝ), (∀ i, 0 < r i) ∧ (∀ j, 0 < c j) ∧ (∀ i, ∑ j, r i * A i j * c j = 1 / m) ∧ (∀ j, ∑ i, r i * A i j * c j = 1 / n) := by sorry
end OMA.S_mo_57962
