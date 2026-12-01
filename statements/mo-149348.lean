import Mathlib
/-!
# How a unitary corepresentation of a Hopf C*-algebra deals with the antipode
https://mathoverflow.net/questions/149348

We work on the algebraic Hopf algebra of coefficients, expressing the corepresentation identity in an orthonormal basis. No analytic hypotheses are needed.
-/
namespace OMA.S_mo_149348
open scoped TensorProduct Matrix

theorem main : ∀ (A : Type*) [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (U : Matrix ι ι A),
    (∀ i j, Coalgebra.comul (R := ℂ) (U i j) = ∑ k, U i k ⊗ₜ[ℂ] U k j) →
    U ∈ unitary (Matrix ι ι A) → ∀ i j,
    HopfAlgebra.antipode ℂ (U i j) = star (U j i) := by sorry
end OMA.S_mo_149348
