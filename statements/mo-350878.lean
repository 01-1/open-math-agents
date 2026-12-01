import Mathlib

/-! # Which operators are "really truly positive"?
The proposed eigenvalue characterization from https://mathoverflow.net/questions/350878 . -/
namespace OMA.S_mo_350878

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] (G : H →L[ℂ] H),
    (∀ t : ℝ, 0 < t → ‖NormedSpace.exp ((-t) • G) *
      NormedSpace.exp ((-t) • ContinuousLinearMap.adjoint G)‖ < 1) ↔
    (∀ z : ℂ, Module.End.HasEigenvalue (G + ContinuousLinearMap.adjoint G).toLinearMap z →
      z.im = 0 ∧ 0 ≤ z.re) := by sorry

end OMA.S_mo_350878
