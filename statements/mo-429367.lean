import Mathlib

/-! # Jacobi formula for matrices: variations
Source: https://mathoverflow.net/questions/429367

There is no restriction relating the three scalar quantities alone: already among
smooth real 2-by-2 paths, with the matrix invertible at the evaluation point,
every triple with nonzero matrix determinant is attained.
-/
namespace OMA.S_mo_429367
open scoped ContDiff Matrix.Norms.Elementwise

theorem main : ∀ x : ℝ, x ≠ 0 → ∀ v d : ℝ,
  ∃ (A : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ),
    ContDiff ℝ ∞ A ∧ HasDerivAt A V 0 ∧ (A 0).det = x ∧ V.det = v ∧
    HasDerivAt (fun t => (A t).det) d 0 := by sorry
end OMA.S_mo_429367
