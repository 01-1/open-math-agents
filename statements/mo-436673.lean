import Mathlib
/-! # Effect of the surjectivity of Galois representation
https://mathoverflow.net/questions/436673

Write L for the finite Galois division field K(E[m]). We state the implication
for any representation of its Galois group satisfying the stated Weil-pairing
identity. The inverse image of SL₂ is the kernel of determinant composed with ρ.
-/
namespace OMA.S_mo_436673
open IntermediateField
theorem main : ∀ (K L : Type*) [Field K] [NumberField K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (m : ℕ) [NeZero m]
    (ρ : Gal(L/K) →* GL (Fin 2) (ZMod m)) (_hs : Function.Surjective ρ)
    (ζ : L) (_hz : IsPrimitiveRoot ζ m)
    (_hw : ∀ σ, σ ζ = ζ ^ ((ρ σ).det.val.val)),
    fixedField (Matrix.GeneralLinearGroup.det.comp ρ).ker = K⟮ζ⟯ := by sorry
end OMA.S_mo_436673
