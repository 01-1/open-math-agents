import Mathlib
/-! # Concentration Inequalities for the Exponential of Weighted Bernoulli Sums
https://mathoverflow.net/questions/337332

Use the canonical joint law on Boolean vectors. The moment parameter `q` can be optimized. -/
namespace OMA.S_mo_337332
noncomputable def mass {n : ℕ} (p : ℝ) (x : Fin n → Bool) : ℝ := ∏ i, if x i then p else 1-p
noncomputable def G {n : ℕ} (c : ℝ) (a : Fin n → ℝ) (x : Fin n → Bool) : ℝ := Real.exp (c * ∑ i, if x i then a i else 0)

theorem main : ∀ (n : ℕ), 0 < n → ∀ (p c t q : ℝ), 0 ≤ p → p ≤ 1 → 0 < t → 0 < q → ∀ (a : Fin n → ℝ), (∀ i, a i = 1 ∨ a i = -1) →
  let μ := ∑ x, mass p x * G c a x
  (∑ x : Fin n → Bool, if G c a x - μ > t then mass p x else 0) ≤
    (∏ i, (1-p + p * Real.exp (q*c*a i))) / (μ+t)^q := by sorry
end OMA.S_mo_337332
