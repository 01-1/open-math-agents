import Mathlib

/-! # Characterization of a Bochner/strongly measurable function solely as a random element
https://mathoverflow.net/questions/415555
-/
namespace OMA.S_mo_415555
open MeasureTheory TopologicalSpace
universe u

theorem main : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    (∃ m : MeasurableSpace E, ∀ (Ω : Type u) [a : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E),
      StronglyMeasurable X ↔ @Measurable Ω E a m X) ↔ SeparableSpace E := by sorry
end OMA.S_mo_415555
