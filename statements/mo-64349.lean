import Mathlib
/-! # Multiplying two probability distributions represented by particles
https://mathoverflow.net/questions/64349

Use point masses (densities with respect to counting measure). Repeated locations are allowed.
-/
namespace OMA.S_mo_64349
open scoped BigOperators
noncomputable def mass {ι X : Type*} [Fintype ι] [DecidableEq X] (x : ι → X) (w : ι → ℝ) (a : X) : ℝ :=
  ∑ i, if x i = a then w i else 0

theorem main : ∀ {I J X : Type} [Fintype I] [Fintype J] [DecidableEq X]
    (x : I → X) (y : J → X) (u : I → ℝ) (v : J → ℝ),
    (∀ i, 0 ≤ u i) → (∀ j, 0 ≤ v j) → (∑ i, u i) = 1 → (∑ j, v j) = 1 →
    let w := fun i => u i * mass y v (x i)
    let Z := ∑ i, w i
    (∀ a, mass x w a = mass x u a * mass y v a) ∧
    (0 < Z ↔ ∃ i j, 0 < u i ∧ 0 < v j ∧ x i = y j) ∧
    (0 < Z → (∀ i, 0 ≤ w i / Z) ∧ (∑ i, w i / Z) = 1 ∧
      ∀ a, mass x (fun i => w i / Z) a = mass x u a * mass y v a / Z) := by sorry
end OMA.S_mo_64349
