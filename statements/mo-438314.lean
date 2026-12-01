import Mathlib
/-! # A term for a submonoid of a free abelian monoid?
Source: https://mathoverflow.net/questions/438314
A characterization by a point-separating, pointwise finitely supported set of natural-valued additive homomorphisms.
-/
namespace OMA.S_mo_438314
universe u
theorem main : ∀ (M : Type u) [AddCommMonoid M],
    (∃ (ι : Type u) (f : M →+ (ι →₀ ℕ)), Function.Injective f) ↔
    ∃ S : Set (M →+ ℕ),
      (∀ x y : M, (∀ h ∈ S, h x = h y) → x = y) ∧
      (∀ x : M, {h : M →+ ℕ | h ∈ S ∧ h x ≠ 0}.Finite) := by sorry
end OMA.S_mo_438314
