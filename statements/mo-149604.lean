import Mathlib
/-! # Sum of binomial coefficients weighted by a lower incomplete regularized gamma function
https://mathoverflow.net/questions/149604
-/
namespace OMA.S_mo_149604
/-- Integer-shape regularized lower gamma, with its limiting value at shape zero. -/
noncomputable def P : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, t => (∫ x : ℝ in 0..t, Real.exp (-x) * x^k) / (k.factorial : ℝ)
noncomputable def S (n : ℕ) (l t : ℝ) := ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*l^k*P k t
noncomputable def cut (n : ℕ) (l u : ℝ) := ∑ k ∈ Finset.range (⌊u⌋₊+1), (n.choose k : ℝ)*l^k
/-- Proposed cutoff bounds (1). -/
theorem main : ∀ (n : ℕ) (l t c : ℝ), 0 < l → 0 < t → 0 < c → t+c*Real.sqrt t < n → cut n l t ≤ S n l t ∧ S n l t ≤ cut n l (t+c*Real.sqrt t) := by sorry
end OMA.S_mo_149604
