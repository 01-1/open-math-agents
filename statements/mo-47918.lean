import Mathlib

open scoped BigOperators

namespace OMA.S_mo_47918

noncomputable def radialCost {ι E : Type*} [Fintype ι] [PseudoMetricSpace E]
    (p : ι → E) (r : ℝ) (c : E) : ℝ :=
  ∑ i, (dist (p i) c - r)^2

noncomputable def directionCost {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p u : ι → E) (r : ℝ) (c : E) : ℝ :=
  ∑ i, ‖p i - (c + r • u i)‖^2

noncomputable def centerFor {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p u : ι → E) (r : ℝ) : E :=
  (Fintype.card ι : ℝ)⁻¹ • (∑ i, (p i - r • u i))

theorem main : ∀ (ι E : Type*) [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E]
    (p : ι → E) (r : ℝ) (i₀ : ι) (c₀ u₀ : E), 0 ≤ r → ‖u₀‖ = 1 →
    (∃ c : E, dist c (p i₀) ≤ r + Real.sqrt (radialCost p r c₀) ∧
      ∀ x : E, radialCost p r c ≤ radialCost p r x) ∧
    (∀ x y : E, |radialCost p r x - radialCost p r y| ≤
      dist x y * (∑ i, (|dist (p i) x - r| + |dist (p i) y - r|))) ∧
    (∀ c : E, ∃ u : ι → E, (∀ i, ‖u i‖ = 1) ∧
      directionCost p u r c = radialCost p r c ∧
      ∀ v : ι → E, (∀ i, ‖v i‖ = 1) → radialCost p r c ≤ directionCost p v r c) ∧
    (∀ (u : ι → E) (c : E), directionCost p u r c =
      directionCost p u r (centerFor p u r) +
        (Fintype.card ι : ℝ) * ‖c - centerFor p u r‖^2) := by
  sorry

end OMA.S_mo_47918
