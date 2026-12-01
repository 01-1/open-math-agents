import Mathlib

/-! # When does a module homomorphism on a product module into the ground ring depend only on finitely many coordinates?

Source: https://mathoverflow.net/questions/501696
-/
namespace OMA.S_mo_501696

theorem main : ∀ (R : Type) [CommRing R] [Nontrivial R]
    (φ : (ℕ → R) →ₗ[R] R), ∃ (s : Finset ℕ) (a : ℕ → R),
      ∀ x : ℕ → R, φ x = ∑ k ∈ s, a k * x k := by sorry

end OMA.S_mo_501696
