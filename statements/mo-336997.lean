import Mathlib

/-!
# Boundary decay of top eigenvectors of the discrete Dirichlet Laplacian

Source: https://mathoverflow.net/questions/336997

The question asks for a direct proof that the first coordinate of a normalized
top eigenvector of the Dirichlet second difference on a path of length N is
O(N⁻³ᐟ²). The matrix below has size N = n + 1 and uses zero-based coordinates.
-/

namespace OMA.S_mo_336997

open scoped Matrix

def secondDifference (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j =>
    (if i = j then -2 else 0) +
    (if j.val + 1 = i.val then 1 else 0) +
    (if j.val = i.val + 1 then 1 else 0)

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (lam : ℝ) (v : Fin (n + 1) → ℂ),
    IsGreatest (spectrum ℝ (secondDifference n)) lam →
    secondDifference n *ᵥ v = (lam : ℂ) • v →
    (∑ i, ‖v i‖ ^ 2) = 1 →
    ‖v 0‖ ≤ C / (((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by
  sorry

end OMA.S_mo_336997
