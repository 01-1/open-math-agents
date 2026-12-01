import Mathlib
/-! # Can computers take uniform samples from a polytope?
https://mathoverflow.net/questions/311727

Use linear coordinates on the plane: `A` parametrizes it injectively. The constant Jacobian of a linear change of coordinates cancels in the normalized volume.
-/
namespace OMA.S_mo_311727
open Set MeasureTheory Filter Topology

def grid {V : Type*} {N : ℕ} (A : V → (Fin N → ℝ)) (r : ℕ) : Set V :=
  {x | ∀ i, ∃ a : ℤ, A x i = (a : ℝ) / 10^r}

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (N : ℕ) (A : V →ₗ[ℝ] (Fin N → ℝ)), Function.Injective A → (∀ r, ∃ x ∈ grid A r, x ≠ 0) → ∀ (v : Finset V), let B := convexHull ℝ (v : Set V); (interior B).Nonempty → ∀ E ⊆ B, MeasurableSet E → Tendsto (fun r => (((grid A r ∩ E).ncard : ℝ) / (grid A r ∩ B).ncard)) atTop (𝓝 ((volume E).toReal / (volume B).toReal)) := by sorry
end OMA.S_mo_311727
