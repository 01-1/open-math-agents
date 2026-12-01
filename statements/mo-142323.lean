import Mathlib

/-! # Regarding Ricci curvature of Markov chains
https://mathoverflow.net/questions/142323

Negative answer, by a deterministic Markov kernel on the complete real line.
For the kernel x ↦ δ_(f x), the only coupling of two transition laws is the
point mass at (f x,f y), so their W₁ distance is exactly `dist (f x) (f y)`.
Likewise the n-step law from x is δ_((f^[n]) x). We ask for a counterexample
where even consecutive laws stay a fixed distance apart, from EVERY point start
(so by the triangle inequality they cannot converge to any law in W₁).
-/
namespace OMA.S_mo_142323

theorem main : ∃ (f : ℝ → ℝ) (M κ ε : ℝ), Measurable f ∧ 0 < M ∧ 0 < κ ∧ κ < 1 ∧ 0 < ε ∧
    (∀ x y, M ≤ dist x y → dist (f x) (f y) ≤ (1 - κ) * dist x y) ∧
    (∀ (x : ℝ) (n : ℕ), 1 ≤ n → ε ≤ dist (f^[n] x) (f^[n+1] x)) := by sorry

end OMA.S_mo_142323
