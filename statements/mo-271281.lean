import Mathlib
/-! # The inverse image of a Noetherian topological space
https://mathoverflow.net/questions/271281

A local-on-the-target criterion: each point admits an open neighbourhood
with Noetherian inverse image. -/
namespace OMA.S_mo_271281
open TopologicalSpace
theorem main : ∀ {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [NoetherianSpace B]
    (f : A → B), Continuous f →
    ((∀ b : B, ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ NoetherianSpace (f ⁻¹' V)) ↔ NoetherianSpace A) := by sorry
end OMA.S_mo_271281
