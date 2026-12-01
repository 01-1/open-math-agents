import Mathlib

/-! # Generalized right Perron-Frobenius eigenvector with rationally independent coordinates
https://mathoverflow.net/questions/308204

Counterexample on the graph with one vertex and one loop: there is just one path,
its Markov probability is one, and its length-n product is the nth power. -/
namespace OMA.S_mo_308204

def M : Matrix (Fin 3) (Fin 3) ℤ := !![2,1,1;1,2,1;1,1,1]
noncomputable def A : Matrix (Fin 3) (Fin 3) ℝ := M.map Int.cast

theorem main : M.det = 1 ∧ (∀ i j, 0 < M i j) ∧
  ∀ x : Fin 3 → ℝ, (∑ i, x i) = 1 →
    (∀ n : ℕ, 0 < n → ∃ y : Fin 3 → ℝ, (∀ i, 0 ≤ y i) ∧ (A^n).mulVec y = x) →
    ¬ LinearIndependent ℚ x := by sorry
end OMA.S_mo_308204
