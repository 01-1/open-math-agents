import Mathlib

/-! # Removing an unwanted constraint in proof of Fenchel-Rockafellar theorem
https://mathoverflow.net/questions/325451

The last step after inserting the infimal convolution, with `p` and `q` standing for the two conjugates. The representative `u` satisfies `Aᵀu = -b`, and its difference from the argument `v` of `q` is orthogonal to the range. -/
namespace OMA.S_mo_325451
open scoped InnerProductSpace

theorem main : ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (p : E → EReal) (q : F → EReal),
    (⨅ (b : E) (u : F) (_ : A.adjoint u = -b) (v : F)
      (_ : u - v ∈ (LinearMap.range A.toLinearMap)ᗮ), p b + q v) =
    ⨅ z : F, p (A.adjoint z) + q (-z) := by sorry
end OMA.S_mo_325451
