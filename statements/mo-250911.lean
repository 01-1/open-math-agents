import Mathlib

/-! # Boltzmann equation and the meaning of the marginals
Source: https://mathoverflow.net/questions/250911

At a fixed time let `P` be the exchangeable law of the phase points. On every measurable set the first marginal is the expectation of the fraction of particles in that set.
-/
namespace OMA.S_mo_250911
open MeasureTheory
open scoped ENNReal

theorem main : ∀ {E : Type*} [MeasurableSpace E] (n : ℕ)
    (P : Measure (Fin (n+1) → E)) [IsProbabilityMeasure P],
    (∀ σ : Equiv.Perm (Fin (n+1)), MeasurePreserving (fun z : Fin (n+1) → E => z ∘ σ) P P) →
    ∀ A : Set E, MeasurableSet A →
    (P.map (fun z => z (0 : Fin (n+1)))) A =
      ∫⁻ z, ((n+1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (n+1), A.indicator (fun _ => (1 : ℝ≥0∞)) (z i) ∂P := by sorry

end OMA.S_mo_250911
