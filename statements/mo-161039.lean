import Mathlib
/-! # Angular distribution for Gaussian vector with non-zero mean
https://mathoverflow.net/questions/161039

The input Gaussian is specified by its Lebesgue density (σ is the variance).
The angular law is given by its density relative to surface area; `volumeIoiPow k`
is radial integration on positive radii with weight r^k dr. -/
namespace OMA.S_mo_161039
open MeasureTheory Set
open scoped ENNReal
abbrev E (p : ℕ) := EuclideanSpace ℝ (Fin p)
noncomputable def gaussianPDF {p : ℕ} (m : E p) (σ : ℝ) (x : E p) : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (2 * Real.pi * σ))⁻¹ ^ p * Real.exp (-‖x-m‖^2 / (2*σ)))
theorem main : ∀ (p : ℕ) [NeZero p] (m : E p), m ≠ 0 → ∀ σ : ℝ, 0 < σ → ∀ A : Set (Metric.sphere (0 : E p) 1), MeasurableSet A →
 (volume.withDensity (gaussianPDF m σ)) {x : E p | ‖x‖⁻¹ • x ∈ Subtype.val '' A} = ∫⁻ u in A, (∫⁻ r, gaussianPDF m σ ((r : ℝ) • (u : E p)) ∂Measure.volumeIoiPow (p-1)) ∂(volume : Measure (E p)).toSphere := by sorry
end OMA.S_mo_161039
