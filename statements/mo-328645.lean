import Mathlib

/-! # Closable operators on Hilbert modules
https://mathoverflow.net/questions/328645 -/

namespace OMA.S_mo_328645

open Inner

variable {A E : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]

/-- Vectors for which the adjoint pairing is represented by a vector of E. -/
def adjDomain (D : Submodule A E) (T : D →ₗ[A] E) : Set E :=
  {z | ∃ w : E, ∀ x : D, inner A z (T x) = inner A w (x : E)}

/-- The norm closure of the graph is single-valued, i.e. is again an operator graph. -/
theorem main : ∀ (A E : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [TopologicalSpace.SeparableSpace A] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Module A E] [CStarModule A E] [CompleteSpace E]
    (D : Submodule A E) (T : D →ₗ[A] E), Dense (D : Set E) → Dense (adjDomain D T) →
    ∀ x y v : E, (x,y) ∈ closure (Set.range (fun d : D => ((d : E), T d))) →
      (x,v) ∈ closure (Set.range (fun d : D => ((d : E), T d))) → y = v := by sorry

end OMA.S_mo_328645
