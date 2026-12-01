import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Noetherian.Defs

/-!
# Kernel of a map of Tate algebras

Source: https://mathoverflow.net/questions/464580

The topology of a Tate algebra over `ℚ_[p]` can be specified by a ring of
definition `R` with zero-neighborhood basis `p^n R`. A ring of definition
contains the image of the p-adic integers, and inverting `p` in it gives
the whole algebra. The separatedness condition says that the intersection
of the zero-neighborhoods is zero. In this description a morphism is a
`ℚ_[p]`-algebra homomorphism taking the source ring of definition into
`p^(-n)` times the target ring of definition for some natural number `n`.
-/

namespace OMA.S_mo_464580

open scoped Padic

/-- A ring of definition for a separated Tate algebra over the p-adic field. -/
def IsRingOfDefinition (p : ℕ) [Fact p.Prime] {A : Type*}
    [CommRing A] [Algebra ℚ_[p] A] (R : Subring A) : Prop :=
  (∀ z : ℤ_[p], algebraMap ℚ_[p] A (z : ℚ_[p]) ∈ R) ∧
  (∀ x : A, ∃ n : ℕ, (p : A) ^ n * x ∈ R) ∧
  (∀ x : A, (∀ n : ℕ, ∃ r ∈ R, x = (p : A) ^ n * r) → x = 0)

/-- Does every morphism have nonzero kernel when the source has larger Krull dimension? -/
theorem main : ∀ (p : ℕ) [Fact p.Prime]
    (A B : Type*) [CommRing A] [CommRing B] [Algebra ℚ_[p] A] [Algebra ℚ_[p] B]
    [IsNoetherianRing A] [IsNoetherianRing B] (A₀ : Subring A) (B₀ : Subring B)
    (hA : IsRingOfDefinition p A₀) (hB : IsRingOfDefinition p B₀)
    (hDim : ringKrullDim A < ringKrullDim B) (f : B →ₐ[ℚ_[p]] A)
    (hf : ∃ n : ℕ, ∀ x ∈ B₀, (p : A) ^ n * f x ∈ A₀),
    ∃ x : B, x ≠ 0 ∧ f x = 0 := by
  sorry

end OMA.S_mo_464580
