import Mathlib
/-! # Behavior at infinity of an L² function with L² mixed second derivatives
https://mathoverflow.net/questions/458307

Use the Fourier multiplier characterization of the maximal L² domain of the weak mixed derivative. The two copies of `Fin d` index x and y respectively.
-/
namespace OMA.S_mo_458307
open MeasureTheory FourierTransform
noncomputable section
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin d)
abbrev H (d : ℕ) := Lp ℂ 2 (volume : Measure (Space d))
def symbol {d : ℕ} (w : Space d) : ℝ := -(2 * Real.pi)^2 * ∑ i : Fin d, w (.inl i) * w (.inr i)
theorem main : ∀ (d : ℕ), 0 < d → ∀ (f g : H d),
  (∀ᵐ w ∂volume, (𝓕 g : H d) w = (symbol w : ℂ) * (𝓕 f : H d) w) →
  (∫ z, star (f z) * g z) = ∫ z, f z * star (g z) := by sorry
end
end OMA.S_mo_458307
