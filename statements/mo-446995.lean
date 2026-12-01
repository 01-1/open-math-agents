import Mathlib

/-!
# Orthogonal vectors with entries in {-1, 0, 1}
Let 1 be the all-ones vector in dimension n and suppose 1, v_1, ..., v_{n-1} in {-1,0,1}^n
are mutually orthogonal non-zero vectors. The question asks whether this forces
n in {1, 2} or n divisible by 4, and reports that computer checks show that no such
collection exists for n = 3, 5 and 6. This file formalizes exactly the cases n = 3 and n = 5 (the case n = 6 is not formalized):
for n = 3 and 5 there are no vectors v_1, ..., v_{n-1} in {-1,0,1}^n, all non-zero, each
orthogonal to the all-ones vector (coordinate sum zero) and pairwise orthogonal. The general
question is not formalized.

Source: https://mathoverflow.net/questions/446995
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_446995

theorem main : ∀ n : ℕ, n ∈ ({3, 5} : Finset ℕ) →
    ¬ ∃ v : Fin (n - 1) → Fin n → ℤ,
      (∀ i j, v i j ∈ ({-1, 0, 1} : Finset ℤ)) ∧ (∀ i, v i ≠ 0) ∧
      (∀ i, ∑ j, v i j = 0) ∧
      (∀ i k, i ≠ k → ∑ j, v i j * v k j = 0) := by sorry

end OMA.S_mo_446995
