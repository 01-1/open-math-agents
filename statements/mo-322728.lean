import Mathlib
/-! # Measure change bound for function of subgaussian r.v.
https://mathoverflow.net/questions/322728
We use the joint Lebesgue density of independent standard normals in coordinates.
-/
namespace OMA.S_mo_322728
open MeasureTheory Real
noncomputable section
abbrev V (d : ℕ) := Fin d → ℝ
def sqNorm {d : ℕ} (x : V d) : ℝ := ∑ i, x i ^ 2
def density {d : ℕ} (x : V d) : ℝ := (√(2 * π))⁻¹ ^ d * exp (-(sqNorm x) / 2)
def mass {d : ℕ} (a : V d → ℝ) := ∫ x, a x * density x
/-- A moment bound for general observables, and its Gaussian exponential specialization
with exponent tending to one as δ tends to zero. -/
theorem main : ∀ (d : ℕ), 0 < d → ∀ (a : V d → ℝ), Measurable a → (∀ x, a x ∈ Set.Icc 0 1) → 0 < mass a →
 (∀ (f : V d → ℝ) (p : ℝ), Measurable f → (∀ x, 0 ≤ f x) → 1 < p → Integrable (fun x => f x ^ p * density x) →
 mass (fun x => f x * a x) ≤ (1 + mass (fun x => f x ^ p)) * mass a ^ (1 - 1/p)) ∧
 (∀ δ : ℝ, 0 < δ → δ < 1/4 → mass (fun x => exp (δ * sqNorm x) * a x) ≤ (1 + ((√(2 * π))⁻¹ * √(4 * π)) ^ d) * mass a ^ (1 - 4*δ)) := by sorry
end
end OMA.S_mo_322728
