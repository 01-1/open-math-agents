import Mathlib

/-! # Interchanging integrals and continuous linear forms in RKHS
Source: https://mathoverflow.net/questions/231729

Write a signed measure as the difference of its positive and negative Jordan parts.
The Bochner integral against it is the difference of the two ordinary integrals.
The integrand may be any Bochner-integrable feature map, in particular the map
`x ↦ K(·, x)` into the real RKHS. -/
namespace OMA.S_mo_231729
open MeasureTheory

theorem main : ∀ {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (μ : SignedMeasure E) (φ : E → H)
    (L : H →L[ℝ] ℝ), Integrable φ μ.toJordanDecomposition.posPart →
    Integrable φ μ.toJordanDecomposition.negPart →
    L ((∫ x, φ x ∂μ.toJordanDecomposition.posPart) -
       (∫ x, φ x ∂μ.toJordanDecomposition.negPart)) =
    (∫ x, L (φ x) ∂μ.toJordanDecomposition.posPart) -
    (∫ x, L (φ x) ∂μ.toJordanDecomposition.negPart) := by sorry
end OMA.S_mo_231729
