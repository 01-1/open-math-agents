import Mathlib

/-! # When is the torsion submodule a direct factor?
https://mathoverflow.net/questions/235621

The free quotient criterion for the polynomial module of an endomorphism.
-/
namespace OMA.S_mo_235621

theorem main : ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (T : V →ₗ[F] V),
    let P := Submodule.torsion (Polynomial F) (Module.AEval' T)
    P ≠ ⊤ → Module.Free (Polynomial F) (Module.AEval' T ⧸ P) →
      ∃ C : Submodule (Polynomial F) (Module.AEval' T), IsCompl P C := by sorry

end OMA.S_mo_235621
