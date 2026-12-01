import Mathlib

/-! # When can a state on a C*-algebra descend to a quotient?
https://mathoverflow.net/questions/389165 -/
namespace OMA.S_mo_389165

/-- Positivity on squares and norm one (also for nonunital algebras). -/
def IsState {A : Type*} [NonUnitalCStarAlgebra A] (f : A →L[ℂ] ℂ) : Prop :=
  (∀ x, 0 ≤ (f (star x * x)).re ∧ (f (star x * x)).im = 0) ∧ ‖f‖ = 1

/-- A presentation of the abelianization: the quotient norm and the minimality
of the kernel among closed two-sided ideals containing the commutators. -/
structure Abelianization {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCommCStarAlgebra B] (q : A →⋆ₙₐ[ℂ] B) : Prop where
  onto : Function.Surjective q
  contract : ∀ x, ‖q x‖ ≤ ‖x‖
  lift_norm : ∀ b : B, ∀ ε : ℝ, 0 < ε → ∃ a, q a = b ∧ ‖a‖ ≤ ‖b‖ + ε
  minimal : ∀ I : Submodule ℂ A, IsClosed (I : Set A) →
    (∀ a x : A, x ∈ I → a*x ∈ I ∧ x*a ∈ I) →
    (∀ x y : A, x*y-y*x ∈ I) → ∀ a, q a = 0 → a ∈ I

/-- For a trace, descent is equivalent to cyclic symmetry extending to
interchange of the first two factors in all third moments. -/
theorem main : ∀ {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCommCStarAlgebra B]
    (q : A →⋆ₙₐ[ℂ] B) (_ : Abelianization q) (φ : A →L[ℂ] ℂ) (_ : IsState φ)
    (_ : ∀ a b, φ (a*b) = φ (b*a)),
    (∃ ψ : B →L[ℂ] ℂ, IsState ψ ∧ ∀ a, ψ (q a) = φ a) ↔
    ∀ x y z, φ (x*y*z) = φ (y*x*z) := by sorry
end OMA.S_mo_389165
