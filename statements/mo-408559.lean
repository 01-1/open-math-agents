import Mathlib
/-! # Submersion and fiber bundle
https://mathoverflow.net/questions/408559

We seek an example among countable disjoint unions of open subsets of the line.
Projection is the identity in the real coordinate chart on each summand, hence is
a smooth submersion. Fibers are discrete zero-manifolds, indexed at x by the
summands containing x, so bijections of these index sets are diffeomorphisms.
The last condition negates the existence of local product charts over every point.
-/
namespace OMA.S_mo_408559
abbrev Total (U : ℕ → Set ℝ) := {p : ℝ × ℕ // p.1 ∈ U p.2}
def proj {U : ℕ → Set ℝ} (p : Total U) : ℝ := p.val.1

theorem main : ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧
 (∀ x : ℝ, Nonempty ({n : ℕ // x ∈ U n} ≃ ℕ)) ∧
 ¬ ∀ x : ℝ, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧
 ∃ h : {p : Total U // proj p ∈ V} ≃ₜ V × ℕ, ∀ p, (h p).1.val = proj p.val := by sorry
end OMA.S_mo_408559
