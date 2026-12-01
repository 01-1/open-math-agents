import Mathlib
/-! # Acceleration via smoothing
Source: https://mathoverflow.net/questions/74976
-/
namespace OMA.S_mo_74976
noncomputable section
/-- Original approximation at a positive integer. -/
def f (n : ℕ) : ℝ := (harmonic n : ℝ) - Real.log n
/-- The question's explicit evaluation of the integral at integer arguments. -/
def F (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, ((n : ℝ) - (i+1 : ℕ)) / (i+1 : ℕ)) - n * Real.log n + n
/-- The errors agree exactly and are positive and O(1/n). -/
theorem main : ∀ n : ℕ, 0 < n →
    F n / n - Real.eulerMascheroniConstant = f n - Real.eulerMascheroniConstant ∧
    0 < f n - Real.eulerMascheroniConstant ∧ f n - Real.eulerMascheroniConstant ≤ 1 / (n : ℝ) := by sorry
end
end OMA.S_mo_74976
