import Mathlib
/-! # Approximation a sum involving log and binomial coefficient
https://mathoverflow.net/questions/308969

A uniform additive-error approximation using only the inner binomial coefficients.
-/
namespace OMA.S_mo_308969
noncomputable section
def t (N k i : ℕ) := N.choose i - (if k ≤ i then (N-k).choose (i-k) else 0) + (if 1 ≤ i then (N-k).choose (i-1) else 0)
def m (N i : ℕ) := (N+1).choose i
def f (n : ℕ) : ℝ := (n + (1/2:ℝ)) * Real.log n - n
def S (N k : ℕ) : ℝ := ∑ i ∈ Finset.range (N+1), Real.log (((m N i).choose (t N k i) : ℕ) : ℝ)
def approxS (N k : ℕ) : ℝ := ∑ i ∈ Finset.range (N+1), (f (m N i) - f (t N k i) - f (m N i - t N k i))
theorem main : ∃ C : ℝ, ∀ N k : ℕ, 0 < k → k ≤ N → |S N k - approxS N k| ≤ C * (N+1) := by sorry
end
end OMA.S_mo_308969
