import Mathlib
/-! # Integers in a given box that can be represented by a polynomial
Source: https://mathoverflow.net/questions/157673
-/
namespace OMA.S_mo_157673
open scoped BigOperators
noncomputable def count (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (X B : ℝ) : ℕ :=
  Set.ncard {x : Fin n → ℤ | |(MvPolynomial.eval x F : ℤ)| ≤ X ∧
    (∃ i, B < |(x i : ℝ)|) ∧ ∀ i, |(x i : ℝ)| ≤ 2 * B}
/-- Order of magnitude in X, allowing the implied constants to depend on the box parameter. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ F : MvPolynomial (Fin n) ℤ, 0 < F.totalDegree →
  ∀ B : ℝ, 1 ≤ B → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ X₀ : ℝ, ∀ X ≥ X₀,
    c * X ^ ((n : ℝ) / F.totalDegree) ≤ count n F X B ∧
    (count n F X B : ℝ) ≤ C * X ^ ((n : ℝ) / F.totalDegree) := by sorry
end OMA.S_mo_157673
