import Mathlib

/-! # Invariant subgroups for integer matrix groups
https://mathoverflow.net/questions/472679

Parametrize the invariant subgroups by finite sets of lattice vectors: take the integer span of their full orbits.
-/
namespace OMA.S_mo_472679

theorem main : ∀ (n : ℕ) (_ : 0 < n) (G : Subgroup (GL (Fin n) ℤ)) [Finite G]
    (H : AddSubgroup (Fin n → ℤ)),
    (∀ (g : G) (v : Fin n → ℤ), v ∈ H → (g.val.val).mulVec v ∈ H) ↔
    ∃ S : Finset (Fin n → ℤ), H.toIntSubmodule = Submodule.span ℤ
      {w | ∃ (g : G) (v : Fin n → ℤ), v ∈ S ∧ w = g.val.val.mulVec v} := by sorry

end OMA.S_mo_472679
