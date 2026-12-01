import Mathlib
/-! # Real part of eigenvalues and Laplacian
https://mathoverflow.net/questions/323612 -/
namespace OMA.S_mo_323612
/-- Coordinate eigenvector equation for the block matrix with shift `s`. -/
def Eigen (s z : ℂ) : Prop := ∃ a b c d e f : ℂ,
 (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0 ∨ f ≠ 0) ∧
 a-d=z*a ∧ -e=z*b ∧ c-f=z*c ∧ (2+s)*a-2*b=z*d ∧
 -2*a+(4+s)*b-2*c=z*e ∧ -2*b+(2+s)*c=z*f

theorem main : Eigen 0 0 ∧ (∀ z, Eigen 0 z → 0 ≤ z.re) ∧ (∀ z, Eigen 1 z → 0 < z.re) := by sorry
end OMA.S_mo_323612
