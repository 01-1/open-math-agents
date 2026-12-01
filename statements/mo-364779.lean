import Mathlib

/-! # Going from a class of path functions to a topology
https://mathoverflow.net/questions/364779

Criterion for the unrestricted topology question: each excluded path must be
witnessed by a subset that pulls back to an open set along every allowed path
but not along the excluded one.
-/
namespace OMA.S_mo_364779

theorem main : ∀ (S : Type*) (F : Set (ℝ → S)),
    (∃ T : TopologicalSpace S, ∀ f : ℝ → S,
      f ∈ F ↔ @Continuous ℝ S inferInstance T f) ↔
    ∀ g : ℝ → S, g ∉ F → ∃ U : Set S,
      (∀ f ∈ F, IsOpen (f ⁻¹' U)) ∧ ¬ IsOpen (g ⁻¹' U) := by sorry

end OMA.S_mo_364779
