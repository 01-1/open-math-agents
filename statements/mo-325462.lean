import Mathlib
/-! # Largest weak(-like) topology with respect to which continuous functions are dense in the space of Borel functions
https://mathoverflow.net/questions/325462 -/
namespace OMA.S_mo_325462
open MeasureTheory Filter Set
abbrev I := Set.Icc (0:ℝ) 1
def Good (F : Set (FiniteMeasure I)) : Prop := ∀ f : I → ℝ, Measurable f → (∃ B : ℝ, ∀ x, |f x| ≤ B) → ∃ u : ℕ → C(I, ℝ), ∀ μ ∈ F, Tendsto (fun n => ∫ x, u n x ∂(μ : Measure I)) atTop (nhds (∫ x, f x ∂(μ : Measure I)))
theorem main : ¬ ∃ F : Set (FiniteMeasure I), Good F ∧ ∀ G, Good G → G ⊆ F := by sorry
end OMA.S_mo_325462
