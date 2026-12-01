import Mathlib

/-! # Topological dimension of the image of continuous surjective functions
https://mathoverflow.net/questions/324179

A sufficient condition is that the surjection admit a continuous right inverse.
We compare covering dimensions by comparing all their finite upper bounds.
-/
namespace OMA.S_mo_324179

/-- Every finite open cover admits a finite open refinement of multiplicity at most `n+1`.
Finite families are indexed by initial segments of the natural numbers. -/
def DimLE (Z : Type*) [TopologicalSpace Z] (n : ℕ) : Prop :=
  ∀ (k : ℕ) (U : Fin k → Set Z), (∀ i, IsOpen (U i)) →
    (∀ z, ∃ i, z ∈ U i) → ∃ (l : ℕ) (V : Fin l → Set Z),
    (∀ j, IsOpen (V j)) ∧ (∀ z, ∃ j, z ∈ V j) ∧
    (∀ j, ∃ i, V j ⊆ U i) ∧
    (∀ z (t : Finset (Fin l)), (∀ j ∈ t, z ∈ V j) → t.card ≤ n + 1)

theorem main : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y), Continuous f → Function.Surjective f →
    (∃ s : Y → X, Continuous s ∧ Function.RightInverse s f) →
    ∀ n, DimLE X n → DimLE Y n := by sorry

end OMA.S_mo_324179
