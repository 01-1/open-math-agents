import Mathlib
/-! # “Almost everywhere” in the Pontryagin Maximum Principle?
https://mathoverflow.net/questions/269440

Scalar Mayer problem: x(0)=0, x'=u a.e., maximize x(1), with |u|≤1.
The state is given in integral form. The normal terminal costate is 1
and is constant (the dynamics are state-independent), so H(v)=v.
-/
namespace OMA.S_mo_269440
open MeasureTheory Set
def horizon := Icc (0:ℝ) 1
def admissible (u : ℝ → ℝ) := IntegrableOn u horizon ∧ ∀ t ∈ horizon, u t ∈ Icc (-1) 1
noncomputable def state (u : ℝ → ℝ) (t : ℝ) := ∫ s in Icc 0 t, u s
def optimal (u : ℝ → ℝ) := admissible u ∧ ∀ v, admissible v → state v 1 ≤ state u 1
def maximizes (u : ℝ → ℝ) (t : ℝ) := ∀ v ∈ Icc (-1:ℝ) 1, v ≤ u t
theorem main : ∃ u w : ℝ → ℝ, optimal u ∧ optimal w ∧ (∀ t ∈ horizon, state u t = state w t) ∧ (∀ᵐ t ∂volume.restrict horizon, maximizes u t) ∧ (∃ t ∈ Ioo (0:ℝ) 1, ¬ maximizes u t) ∧ (∀ t ∈ horizon, maximizes w t) := by sorry
end OMA.S_mo_269440
