import Mathlib
/-! # Number of solutions to linear diophantine equations, with natural coefficients in a box
https://mathoverflow.net/questions/361395

The proposed O(2^k) upper bound for the largest fiber, even allowing constants depending on the box side and the coefficient-growth constant. Fin d encodes entries 1 through d by adding one.
-/
namespace OMA.S_mo_361395

def count (k d : ℕ) (a : Fin k → ℕ) (c : ℕ) := Fintype.card {x : Fin k → Fin d // ∑ i, a i * ((x i).val + 1) = c}

theorem main : ∀ d A : ℕ, 0 < d → 0 < A → ∃ C K : ℕ, ∀ k ≥ K, 0 < k → ∀ a : Fin k → ℕ, (∀ i, 0 < a i ∧ a i ≤ A * d * 2^(i.val+1)) → ∀ c : ℕ, count k d a c ≤ C * 2^k := by sorry
end OMA.S_mo_361395
