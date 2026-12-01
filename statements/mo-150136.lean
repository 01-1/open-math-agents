import Mathlib
/-! # From elementary equivalence to isomorphism
https://mathoverflow.net/questions/150136

A sufficient condition on both structures: every element is named by a closed term.
-/
namespace OMA.S_mo_150136
open FirstOrder FirstOrder.Language
universe u v w z
theorem main : ∀ (L : FirstOrder.Language.{u,v}) (M : Type w) (N : Type z) [L.Structure M] [L.Structure N] [Nonempty M] [Nonempty N],
    Function.Surjective (Term.realize (L := L) (default : Empty → M)) →
    Function.Surjective (Term.realize (L := L) (default : Empty → N)) →
    L.ElementarilyEquivalent M N → Nonempty (L.Equiv M N) := by sorry
end OMA.S_mo_150136
