import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

universe u

open CategoryTheory SSet Limits Simplicial

namespace OMA.S_mo_408690

/-- If `K` is a Kan complex, then every simplicial map `Δ[n] × Λ[m + 1, k] → K`
extends along `id × horn.ι` to a simplicial map `Δ[n] × Δ[m + 1] → K`. -/
theorem main :
    ∀ {K : SSet.{u}} [KanComplex K] (n m : ℕ) (k : Fin (m + 2))
      (f : ((Δ[n] : SSet.{u}) ⨯ (horn (m + 1) k : SSet.{u})) ⟶ K),
      ∃ g : ((Δ[n] : SSet.{u}) ⨯ (Δ[m + 1] : SSet.{u})) ⟶ K,
        prod.map (𝟙 (Δ[n] : SSet.{u})) (horn (m + 1) k).ι ≫ g = f := by
  sorry

end OMA.S_mo_408690
