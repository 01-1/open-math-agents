import Mathlib

/-! # A compact T1 topological space has a proper dense subset to which it is homeomorphic. What can be said about the space?
Source: https://mathoverflow.net/questions/209391

There is an infinite strictly descending chain of dense copies starting with X and D. This holds without separation or compactness. In the compact case D is compact but not closed and X cannot be Hausdorff; in the T1 case every open neighborhood of a missing point meets D infinitely often.
-/
namespace OMA.S_mo_209391

theorem main : ∀ {X : Type*} [TopologicalSpace X] {D : Set X},
    D ⊂ Set.univ → Dense D → (X ≃ₜ D) →
    (∃ A : ℕ → Set X, A 0 = Set.univ ∧ A 1 = D ∧
      ∀ n, A (n+1) ⊂ A n ∧ Dense (A n) ∧ Nonempty (X ≃ₜ A n)) ∧
    (CompactSpace X → IsCompact D ∧ ¬ IsClosed D ∧ ¬ T2Space X) ∧
    (T1Space X → ∀ U : Set X, IsOpen U → (U \ D).Nonempty → (U ∩ D).Infinite) := by sorry

end OMA.S_mo_209391
