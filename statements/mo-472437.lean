import Mathlib
/-! # Approximation of poset
Source: https://mathoverflow.net/questions/472437
-/
namespace OMA.S_mo_472437
noncomputable def sigmoid (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))
theorem main : ∀ (n : ℕ) [PartialOrder (Fin n)] (p : Fin n → Fin n → ℝ),
  (∀ i j, 0 ≤ p i j ∧ p i j ≤ 1) → (∀ i j, p i j = 1 - p j i) →
  (∀ i, p i i = 1/2) → (∀ i j, i ≠ j → (i ≤ j ↔ p i j < 1/2)) →
  (∀ i j, i ≠ j → ((¬ i ≤ j ∧ ¬ j ≤ i) ↔ p i j = 1/2)) →
  ∃ c : ℝ, 0 < c ∧ ∀ a : Fin n → ℝ, c ≤ ∑ i, ∑ j, |sigmoid (a i - a j) - p i j| := by sorry
end OMA.S_mo_472437
