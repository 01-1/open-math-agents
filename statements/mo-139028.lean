import Mathlib
/-! # Can I conclude that a morphism of vector bundles is zero if it is so fiberwise?
https://mathoverflow.net/questions/139028

Affine-local matrix formulation: on trivializing affines over Spec A the fiber
restriction applies B → κ(p) ⊗[A] B to every coefficient. -/
namespace OMA.S_mo_139028
open TensorProduct
 theorem main : ∀ (A B : Type) [CommRing A] [CommRing B] [IsNoetherianRing A]
    [IsNoetherianRing B] [Algebra A B] [Module.Flat A B]
    (m n : ℕ) (M : Matrix (Fin m) (Fin n) B),
    (∀ p : PrimeSpectrum A, M.map (Algebra.TensorProduct.includeRight (R := A)
       (A := p.asIdeal.ResidueField) (B := B)) = 0) → M = 0 := by sorry
end OMA.S_mo_139028
