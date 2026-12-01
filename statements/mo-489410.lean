import Mathlib

/-!
# Extensions of c.b. homomorphisms

Source: https://mathoverflow.net/questions/489410

A positive family of examples: embed any nonzero unital C*-algebra D diagonally
in D × D. The domain of the homomorphism on the diagonal is parametrized by D
via this faithful unital star homomorphism. Equality of all admissible matrix
norm bounds in particular gives equality of their infima (the cb norms).
-/
namespace OMA.S_mo_489410
open scoped ComplexOrder

abbrev diagonal (D : Type*) [CStarAlgebra D] : D →⋆ₐ[ℂ] D × D :=
  (StarAlgHom.id ℂ D).prod (StarAlgHom.id ℂ D)

def cbBounds {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (f : A →ₐ[ℂ] B) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ (n : ℕ) (x : CStarMatrix (Fin (n+1)) (Fin (n+1)) A),
    ‖x.map f‖ ≤ c * ‖x‖}

theorem main : ∀ (D : Type*) [CStarAlgebra D] [Nontrivial D] [PartialOrder D] [StarOrderedRing D],
    Function.Injective (diagonal D) ∧ IsClosed (Set.range (diagonal D)) ∧
    ¬ Function.Surjective (diagonal D) ∧
    ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (φ : D →ₐ[ℂ] (H →L[ℂ] H)), (cbBounds φ).Nonempty →
      ∃ ψ : (D × D) →ₐ[ℂ] (H →L[ℂ] H),
        (∀ d, ψ (diagonal D d) = φ d) ∧ (cbBounds ψ).Nonempty ∧ cbBounds ψ = cbBounds φ := by
  sorry
end OMA.S_mo_489410
