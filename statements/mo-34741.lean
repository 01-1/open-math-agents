import Mathlib
/-! # Defining a topology by means of closed subsets in a topos
https://mathoverflow.net/questions/34741

In the Heyting order of subobjects, use bounds to express arbitrary unions and intersections. The extra stability condition concerns double pseudocomplements of closed subobjects.
-/
namespace OMA.S_mo_34741
theorem main :
    (∀ (H : Type*) [HeytingAlgebra H] (F : Set H),
      ⊥ ∈ F → ⊤ ∈ F → (∀ a ∈ F, ∀ b ∈ F, a ⊔ b ∈ F) →
      (∀ (s : Set H) (m : H), s ⊆ F → IsGLB s m → m ∈ F) →
      (∀ a ∈ F, aᶜᶜ ∈ F) →
      let O : Set H := {u | uᶜ ∈ F}
      ⊥ ∈ O ∧ ⊤ ∈ O ∧ (∀ u ∈ O, ∀ v ∈ O, u ⊓ v ∈ O) ∧
        (∀ (s : Set H) (j : H), s ⊆ O → IsLUB s j → j ∈ O)) ∧
    (∀ (H : Type*) [BooleanAlgebra H] (F : Set H), ∀ a ∈ F, aᶜᶜ ∈ F) := by sorry
end OMA.S_mo_34741
