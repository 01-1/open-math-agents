import Mathlib
/-! # Push-forward of sum of two maps
Source: https://mathoverflow.net/questions/203006

The sum law is the addition image of a coupling of the two image laws. Masses
of two sets in the marginals force mass in any Borel set containing their sums.
-/
namespace OMA.S_mo_203006
open MeasureTheory
open scoped ContDiff
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
theorem main : ∀ (n m : ℕ) (_hm : 0 < m) (_hd : m < n) (μ : Measure (E n)) [IsProbabilityMeasure μ]
    (f g : E n → E m) (_hf : ContDiff ℝ ∞ f) (_hg : ContDiff ℝ ∞ g),
    (∃ π : Measure (E m × E m), IsProbabilityMeasure π ∧ π.map Prod.fst = μ.map f ∧
      π.map Prod.snd = μ.map g ∧ π.map (fun p => p.1 + p.2) = μ.map (f + g)) ∧
    ∀ A B C : Set (E m), MeasurableSet A → MeasurableSet B → MeasurableSet C →
      (∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) →
      μ.map f A + μ.map g B ≤ 1 + μ.map (f + g) C := by sorry
end OMA.S_mo_203006
