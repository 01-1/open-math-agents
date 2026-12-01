import Mathlib
/-! # quasi-Banach function spaces are subspace of $L_p$
https://mathoverflow.net/questions/419577

Negative answer by a weighted Banach lattice: for a measurable finite envelope
`w ≥ 1`, take all `f` with `f / w ∈ L∞`, with norm `‖f / w‖∞` modulo a.e.
equality. Division by `w` is an order isometry onto ordinary `L∞` (inverse:
multiplication by `w`), so this is a complete solid function lattice containing
the bounded functions.
-/
namespace OMA.S_mo_419577
open MeasureTheory
noncomputable abbrev μ := volume.restrict (Set.Icc (0:ℝ) 1)
theorem main : ∃ w : ℝ → ℝ, Measurable w ∧ (∀ x, 1 ≤ w x) ∧
  ∀ p : ℝ, 0 < p → ∃ f : ℝ → ℝ, MemLp (fun x => f x / w x) ⊤ μ ∧ ¬ MemLp f (ENNReal.ofReal p) μ := by sorry
end OMA.S_mo_419577
