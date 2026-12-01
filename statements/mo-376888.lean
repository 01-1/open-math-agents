import Mathlib

/-! # Conditions for which level sets are diffeomorphic to one another
https://mathoverflow.net/questions/376888

A counterexample already in dimension one rules out even a bijection. A separate
sufficient condition in arbitrary dimension is a radial profile strictly increasing
on nonnegative radii, with a positive zero and range covering the nonnegative levels.
The equivalences in this case are restrictions of ambient linear diffeomorphisms.
-/
namespace OMA.S_mo_376888
open MeasureTheory

theorem main :
    (∃ f : ℝ → ℝ, (∃ K, LipschitzWith K f) ∧ (∀ᵐ x ∂volume, 0 < |deriv f x|) ∧
      IsCompact {x | f x = 0} ∧ ∃ c : ℝ, 0 < c ∧
      (∃ x, f x = 0) ∧ (∃ x, f x = c) ∧ ¬ Nonempty ({x // f x = 0} ≃ {x // f x = c})) ∧
    (∀ (d : ℕ) (_ : 0 < d) (g : ℝ → ℝ) (r : ℝ), 0 < r → g r = 0 →
      StrictMonoOn g (Set.Ici 0) → (∀ t ≥ (0:ℝ), ∃ s ≥ (0:ℝ), g s = t) →
      ∀ c ≥ (0:ℝ), ∃ L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
        Set.image L {x | g ‖x‖ = 0} = {x | g ‖x‖ = c}) := by sorry
end OMA.S_mo_376888
