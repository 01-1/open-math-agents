import Mathlib
/-! # What are the conditions for the dual of the exterior algebra to be isomorphic to the exterior algebra of the dual?
Source: https://mathoverflow.net/questions/479492

The unrestricted canonical comparison, specified on pure exterior products by the determinant pairing (and zero between unequal degrees).
-/
namespace OMA.S_mo_479492

theorem main : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M],
  ∃ e : ExteriorAlgebra R (Module.Dual R M) ≃ₗ[R] Module.Dual R (ExteriorAlgebra R M),
    (∀ n (f : Fin n → Module.Dual R M) (v : Fin n → M),
      e (ExteriorAlgebra.ιMulti R n f) (ExteriorAlgebra.ιMulti R n v) =
        Matrix.det (Matrix.of fun i j => f i (v j))) ∧
    (∀ n m, n ≠ m → ∀ (f : Fin n → Module.Dual R M) (v : Fin m → M),
      e (ExteriorAlgebra.ιMulti R n f) (ExteriorAlgebra.ιMulti R m v) = 0) := by sorry
end OMA.S_mo_479492
