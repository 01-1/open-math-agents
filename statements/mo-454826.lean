import Mathlib
/-! # Fractional Brownian motion covariance with a twist
https://mathoverflow.net/questions/454826 -/
namespace OMA.S_mo_454826
noncomputable def base (H t s : ℝ) := (t^(2*H) + s^(2*H) - |t-s|^(2*H))/2
noncomputable def cov (H D t s : ℝ) := base H t s + D*t^H*s^H
theorem main : ∀ H D : ℝ, 0 < H → H < 1 →
  (∀ (n : ℕ) (t c : Fin n → ℝ), (∀ i, 0 ≤ t i) → 0 ≤ ∑ i, ∑ j, c i * c j * cov H D (t i) (t j)) → 0 ≤ D := by sorry
end OMA.S_mo_454826
