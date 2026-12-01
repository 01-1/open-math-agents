import Mathlib

/-!
# inverse M-matrix times mixed-sign vector

Source: https://mathoverflow.net/questions/101651
Credit: @marcusbuffett

The indices can be tested directly from the input matrix and vector.
For each nonsingular principal deletion, multiply its determinant
by each column-replacement determinant. The index works exactly when
all these products are nonnegative. This avoids choosing a solution
or a null vector for the original singular system.
-/

open Matrix

namespace OMA.S_mo_101651

def delete (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Matrix {j : Fin n // j ≠ i} {j : Fin n // j ≠ i} ℝ :=
  M.submatrix Subtype.val Subtype.val

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : Fin n),
    let A := delete n M i
    let c : {j : Fin n // j ≠ i} → ℝ := fun j => b j.val
    A.det ≠ 0 →
      ((∃ x, A *ᵥ x = c ∧ ∀ j, 0 ≤ x j) ↔
        ∀ j, 0 ≤ A.det * (A.updateCol j c).det) := by
  sorry

end OMA.S_mo_101651
