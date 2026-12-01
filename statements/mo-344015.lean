import Mathlib
/-! # Is there any geometric interpretation for the trace of Fisher information matrix?
https://mathoverflow.net/questions/344015

In any Euclidean orthonormal frame, the trace is the mean squared length of the log-density gradient. Equivalently it is the total directional information along that frame.
-/
namespace OMA.S_mo_344015
open MeasureTheory
open scoped BigOperators
abbrev E (p : ℕ) := EuclideanSpace ℝ (Fin p)
noncomputable def law {X : Type*} [MeasurableSpace X] {p : ℕ} (ν : Measure X) (ρ : E p → X → ℝ) (t : E p) := ν.withDensity (fun x => ENNReal.ofReal (ρ t x))
noncomputable def fisher {X : Type*} [MeasurableSpace X] {p : ℕ} (μ : Measure X) (s : X → E p) (b : OrthonormalBasis (Fin p) ℝ (E p)) : Matrix (Fin p) (Fin p) ℝ := fun i j => ∫ x, inner ℝ (b i) (s x) * inner ℝ (b j) (s x) ∂μ
theorem main : ∀ {X : Type*} [MeasurableSpace X] {p : ℕ} (hp : 0 < p) (ν : Measure X) (Θ : Set (E p)) (ρ : E p → X → ℝ) (t : E p) (ht : t ∈ Θ) (hρ : ∀ u ∈ Θ, Measurable (ρ u) ∧ (∀ x, 0 ≤ ρ u x) ∧ IsProbabilityMeasure (law ν ρ u)) (s : X → E p) (hs : ∀ᵐ x ∂law ν ρ t, HasGradientAt (fun u => Real.log (ρ u x)) (s x) t) (b : OrthonormalBasis (Fin p) ℝ (E p)) (hfin : ∀ i j, Integrable (fun x => inner ℝ (b i) (s x) * inner ℝ (b j) (s x)) (law ν ρ t)), (fisher (law ν ρ t) s b).trace = ∫ x, ‖s x‖ ^ 2 ∂law ν ρ t := by sorry
end OMA.S_mo_344015
