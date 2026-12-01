import Mathlib
/-! # Are schemes which agree on an open set and its complement equal?
https://mathoverflow.net/questions/202553

Affine-plane formulation. Removing the origin gives the union of the two coordinate principal opens. `closedFromU` says the ideal is contracted from this open (scheme-theoretic closure). Equality of the localized intersections is expressed by clearing powers of each coordinate. The boundary point is integral and normal; primeness requires the closure of the intersection to be integral as well. -/
namespace OMA.S_mo_202553
noncomputable section
open Polynomial
abbrev R := Polynomial (Polynomial ℚ)
abbrev x : R := C X
abbrev y : R := X
def closedFromU (I : Ideal R) := ∀ f : R, (∃ n : ℕ, x^n*f ∈ I) → (∃ n : ℕ, y^n*f ∈ I) → f ∈ I
abbrev D : Ideal R := Ideal.span {x,y}
theorem main : ∀ A B K : Ideal R, closedFromU A → closedFromU B → closedFromU K → K.IsPrime → A ⊔ B ≤ K → (∀ f ∈ K, ∀ t ∈ ({x,y} : Set R), ∃ n : ℕ, t^n*f ∈ A ⊔ B) → K ⊔ D = A ⊔ D → K ⊔ D = B ⊔ D → K = A ⊔ B := by sorry
end
end OMA.S_mo_202553
