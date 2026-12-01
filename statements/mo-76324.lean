import Mathlib

/-! # Forcing the existence of a Condorcet Winner
Source: https://mathoverflow.net/questions/76324

Choose coordinates centered at a point of central symmetry. No invariance under
other rotations is required. Assume this center lies in the support, and that
the candidate law almost surely gives distinct distances from the center.
-/
namespace OMA.S_mo_76324
open MeasureTheory
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main : ∀ (μ : Measure Plane) [IsProbabilityMeasure μ],
    MeasurePreserving (fun x : Plane => -x) μ μ →
    (∀ U : Set Plane, IsOpen U → (0 : Plane) ∈ U → 0 < μ U) →
    ∀ (P : Measure (Fin 3 → Plane)) [IsProbabilityMeasure P],
    (∀ᵐ c ∂P, Function.Injective (fun i => ‖c i‖)) →
    ∀ᵐ c ∂P, ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i →
      1 / 2 < μ.real {x | dist x (c i) < dist x (c j)} := by
  sorry
end OMA.S_mo_76324
