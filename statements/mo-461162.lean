import Mathlib
/-! # Why equaliser of product and terminal object is coproduct?
https://mathoverflow.net/questions/461162

The proposed coproduct formula for a sheaf of sets on a discrete space. Here
`Σ x : U, ...` is the disjoint union of the sections on the singleton opens.
-/
namespace OMA.S_mo_461162
open CategoryTheory TopCat TopologicalSpace Opposite

def pointOpen (X : TopCat) [DiscreteTopology X] (x : X) : Opens X :=
  ⟨{x}, isOpen_discrete _⟩

theorem main : ∀ (X : TopCat.{0}) [DiscreteTopology X] (F : X.Sheaf (Type)) (U : Opens X),
    Nonempty (F.obj.obj (op U) ≃ Σ x : U, F.obj.obj (op (pointOpen X x))) := by sorry
end OMA.S_mo_461162
