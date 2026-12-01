import Mathlib
/-! # Reconstructing the Green's function of an initial-value problem of partial differential equation
https://mathoverflow.net/questions/302636

Non-identifiability: even for compatible nonzero initial data, the potential and the time evolution it induces are not determined by two snapshots.
-/
namespace OMA.S_mo_302636
open Complex

def Solves (g : ℝ → ℝ) (f : ℝ → ℝ → ℂ) : Prop := ∀ x t,
  ∃ p q v : ℂ, HasDerivAt (fun y => f y t) p x ∧
    HasDerivAt (deriv (fun y => f y t)) q x ∧ HasDerivAt (f x) v t ∧
    -q + (g x : ℂ) * f x t = I * v

theorem main : ∀ (T : ℝ), 0 < T → ∀ (g : ℝ → ℝ) (f : ℝ → ℝ → ℂ),
  Solves g f → (∃ x, f x 0 ≠ 0) → ∃ (h : ℝ → ℝ) (u : ℝ → ℝ → ℂ),
    h ≠ g ∧ Solves h u ∧ (∀ x, u x 0 = f x 0 ∧ u x T = f x T) ∧ u ≠ f := by sorry
end OMA.S_mo_302636
