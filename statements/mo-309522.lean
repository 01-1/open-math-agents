import Mathlib
/-! # A commutator of multiplication and coordinate differentiation
Source: https://mathoverflow.net/questions/309522
-/
namespace OMA.S_mo_309522
abbrev X (d : ℕ) := Fin d → ℝ
noncomputable def D {d : ℕ} (k : Fin d) (f : X d → ℝ) (x : X d) := fderiv ℝ f x (Pi.single k 1)
noncomputable def T {d : ℕ} (k : Fin d) (B u : X d → ℝ) := B * D k u + D k (B * u)
noncomputable def bracket {d : ℕ} (k : Fin d) (A B u : X d → ℝ) := A * T k B u - T k B (A * u)
def square {d : ℕ} (W : Fin d → X d → ℝ) : X d → ℝ := ∑ i, W i * W i
noncomputable def divergence {d : ℕ} (W : Fin d → X d → ℝ) : X d → ℝ := ∑ i, D i (W i)
theorem main : ∀ (d : ℕ) (k : Fin d),
 (∀ A B u : X d → ℝ, Differentiable ℝ A → Differentiable ℝ B → Differentiable ℝ u → ∀ x, bracket k A B u x = -2 * B x * D k A x * u x) ∧
 (∀ W : Fin d → X d → ℝ, (∀ i, ContDiff ℝ 2 (W i)) → ∀ u : X d → ℝ, Differentiable ℝ u → ∀ x,
 bracket k (square W - divergence W) (W k) u x = -2 * W k x * (D k (square W) x - ∑ i, D k (D i (W i)) x) * u x) := by sorry
end OMA.S_mo_309522
