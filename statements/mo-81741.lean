import Mathlib

/-!
# A quadratic assignment for the nearest permutation conjugate

Source: https://mathoverflow.net/questions/81741

To project QBQᵀ onto the finite permutation orbit of B, maximize the real
Frobenius inner product with the candidate permutation conjugate. This is
a quadratic assignment objective in the permutations of the row and column
indices. The same permutation is used for both indices. The result holds
for arbitrary complex matrices and hence for unitary Q and symmetric B.
-/

namespace OMA.S_mo_81741

open scoped BigOperators

noncomputable def error {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j, Complex.normSq
    (A i j - (σ.permMatrix ℂ * B * (σ.permMatrix ℂ).transpose) i j)

noncomputable def score {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j, (A i j * star (B (σ i) (σ j))).re

theorem main : ∀ (n : ℕ) (Q B : Matrix (Fin n) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin n)),
    let A := Q * B * Q.transpose
    (∀ τ, error A B σ ≤ error A B τ) ↔
      (∀ τ, score A B τ ≤ score A B σ) := by
  sorry

end OMA.S_mo_81741
