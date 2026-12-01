import Mathlib
/-! # Valuation topology vs modified valuation topology
https://mathoverflow.net/questions/256260

We use multiplicative valuations: zero represents infinity and inequalities are reversed.
-/
namespace OMA.S_mo_256260
variable {K G : Type*} [Field K] [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
def balls (v : Valuation K (WithZero G)) (r : WithZero G → WithZero G → Prop) : Set (Set K) :=
  {s | ∃ (a : K) (g : G), s = {x | r (v (x-a)) g}}
theorem main : ∀ [Nontrivial G] (v : Valuation K (WithZero G)),
    TopologicalSpace.generateFrom (balls v (· < ·)) = TopologicalSpace.generateFrom (balls v (· ≤ ·)) := by sorry
end OMA.S_mo_256260
