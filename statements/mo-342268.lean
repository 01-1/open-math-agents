import Mathlib

/-! # View a Dirichlet character as a character of the Galois group
https://mathoverflow.net/questions/342268

Let `E` be an algebraic closure of the rationals and `K` the `N`-th cyclotomic field in it.
Restriction and the cyclotomic exponent isomorphism give the quotient inducing the character. -/
namespace OMA.S_mo_342268

theorem main : ∀ (N : ℕ) [NeZero N] (E K : Type*) [Field E] [Algebra ℚ E]
    [IsAlgClosure ℚ E] [Field K] [NumberField K] [Algebra K E]
    [IsScalarTower ℚ K E] [IsCyclotomicExtension {N} ℚ K] [Normal ℚ K]
    (χ : DirichletCharacter E N),
    let q : Gal(E/ℚ) →* (ZMod N)ˣ :=
      (IsCyclotomicExtension.Rat.galEquivZMod N K).toMonoidHom.comp
        (AlgEquiv.restrictNormalHom K)
    Function.Surjective q ∧ ∃! ρ : Gal(E/ℚ) →* Eˣ, ∀ σ, ρ σ = χ.toUnitHom (q σ) := by sorry

end OMA.S_mo_342268
