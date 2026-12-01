import Mathlib
/-! # Convolution of surface measures
https://mathoverflow.net/questions/140581

We use the local defining-function description of a positive-dimensional embedded
smooth hypersurface with optional boundary. Locally it is the inverse image of
`{0} × [0,1]` by a smooth submersion. The first coordinate is a regular
defining function; the second is a transverse boundary coordinate (which can
be kept strictly between 0 and 1 at interior points). -/
namespace OMA.S_mo_140581
open Set MeasureTheory
open scoped ContDiff

def SmoothHypersurface {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) : Prop :=
  IsCompact S ∧ ∀ x ∈ S, ∃ (U : Set E) (F : E → ℝ × ℝ), IsOpen U ∧ x ∈ U ∧
    ContDiffOn ℝ ∞ F U ∧ Function.Surjective (fderiv ℝ F x) ∧
    ∀ y ∈ U, y ∈ S ↔ (F y).1 = 0 ∧ (F y).2 ∈ Icc 0 1

noncomputable def surface {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (S : Set E) : Measure E :=
  (Measure.hausdorffMeasure ((Module.finrank ℝ E : ℝ) - 1)).restrict S

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E], 2 ≤ Module.finrank ℝ E →
    ∀ S T : Set E, SmoothHypersurface S → SmoothHypersurface T →
    (Measure.map (fun p : E × E => p.1 + p.2) ((surface S).prod (surface T))) ≪ volume := by sorry
end OMA.S_mo_140581
