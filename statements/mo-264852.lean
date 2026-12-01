import Mathlib

/-! # Determining whether a Schur complement is invertible
https://mathoverflow.net/questions/264852

For an invertible lower-right block, the determinant block formula gives an
inverse-free criterion: the saddle-point block matrix is invertible exactly
when the Schur complement is invertible.
-/
namespace OMA.S_mo_264852
open Matrix

theorem main : ∀ (n m : ℕ) [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ), A.PosSemidef → C.PosSemidef → IsUnit C →
    (IsUnit (A + B * C⁻¹ * B.transpose) ↔ IsUnit (fromBlocks A B B.transpose (-C))) := by sorry
end OMA.S_mo_264852
