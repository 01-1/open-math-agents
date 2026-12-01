import Mathlib

/-! # Minimizing the largest eigenvalue of matrix product
Source: https://mathoverflow.net/questions/385098

For the displayed sum to be defined, A has the same shape (n by m) as BXC.
We ask whether the indicated constrained argmin always contains a matrix.
-/
namespace OMA.S_mo_385098

noncomputable def objective {n m : ℕ} [NeZero n] (D : Matrix (Fin n) (Fin m) ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_mul_conjTranspose_self D).eigenvalues

def feasible {k : ℕ} (X : Matrix (Fin k) (Fin k) ℂ) : Prop := ∀ i j, ‖X i j‖ < 1

theorem main : ∀ (m n k : ℕ) [NeZero m] [NeZero n] [NeZero k]
    (A : Matrix (Fin n) (Fin m) ℂ) (B : Matrix (Fin n) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin m) ℂ), ∃ X : Matrix (Fin k) (Fin k) ℂ, feasible X ∧ ∀ Y : Matrix (Fin k) (Fin k) ℂ, feasible Y →
      objective (A + B * X * C) ≤ objective (A + B * Y * C) := by sorry

end OMA.S_mo_385098
