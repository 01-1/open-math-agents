import Mathlib
/-! # A system of linear equations with way too many unknowns — constructing a bivariate distribution from marginals and the diagonal
https://mathoverflow.net/questions/423090 -/
namespace OMA.S_mo_423090

def Valid {n : ℕ} (p : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∀ i j, p i j = p j i) ∧
  (∀ i, ∑ j, p i j = 1) ∧ (∀ j, ∑ i, p i j = 1)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (a b c : Fin n → Fin n → ℝ),
  Valid a → Valid b → Valid c → ∃ Q : Fin n → Fin n → Fin n → Fin n → ℝ,
  (∀ i j k l, 0 ≤ Q i j k l) ∧
  (∀ j k l, ∑ i, Q i j k l = b k l) ∧
  (∀ i k l, ∑ j, Q i j k l = b k l) ∧
  (∀ i j l, ∑ k, Q i j k l = a i j) ∧
  (∀ i j k, ∑ l, Q i j k l = a i j) ∧
  (∀ i k, ∑ j, Q i j k j = c i k) := by sorry
end OMA.S_mo_423090
